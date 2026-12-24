;; SPDX-License-Identifier: SSPL-1.0
;; Copyright © 2026 Vaelii LLC and the Vaelii contributors.
(ns vaelii.impl.overlay.rebase
  "Replacing a fork's base with an export dump while the fork keeps what it wrote: the
  fork's own premises and its removals of base premises are read by content, its own half
  is emptied, the dump is imported into the base's stores, belief is rebuilt over the
  merged contents, and the premises are asserted again.  And a durable fork's reopen over
  a base that grew or changed (`follow-base!`, `fire-arrivals!`).  A namespace of its own
  because it sits above the dump importer, the index writers and the overlay stores, which
  `vaelii.impl.kb` requires.  See docs/overlay.md, \"Replacing the base\", \"A base that
  grew between mounts\" and \"A base changed below its end\"."
  (:require [clojure.java.io :as io]
            [clojure.set :as set]
            [taoensso.trove :as trove]
            [vaelii.impl.argtype-pass :as argpass]
            [vaelii.impl.chain :as chain]
            [vaelii.impl.checks :as checks]
            [vaelii.impl.decide :as decide]
            [vaelii.impl.disk.codec :as codec]
            [vaelii.impl.disk.files :as dfiles]
            [vaelii.impl.except :as exc]
            [vaelii.impl.integrate :as integrate]
            [vaelii.impl.io.import :as io-import]
            [vaelii.impl.io.text :as text]
            [vaelii.impl.jtms :as jtms]
            [vaelii.impl.kb :as kb]
            [vaelii.impl.kv :as kv]
            [vaelii.impl.memory :as mem]
            [vaelii.impl.naming :as nm]
            [vaelii.impl.observe :as observe]
            [vaelii.impl.overlay.follow :as follow]
            [vaelii.impl.overlay.frozen :as frozen]
            [vaelii.impl.overlay.kv :as okv]
            [vaelii.impl.overlay.mount :as mount]
            [vaelii.impl.overlay.store :as ostore]
            [vaelii.impl.protocols :as p]
            [vaelii.impl.reads :as reads]
            [vaelii.impl.recovery :as recovery]
            [vaelii.impl.reindex :as reindex]
            [vaelii.impl.rewrite-query :as rewrite-query]
            [vaelii.impl.rules :as rules]
            [vaelii.impl.sentex :as sx]
            [vaelii.impl.settle :as settle]
            [vaelii.impl.special :as special]
            [vaelii.impl.strength :as strength]
            [vaelii.impl.taxonomy :as tax]
            [vaelii.impl.types.reasoning :as reasoning]))

(defn fork?
  "Is `kb` a fork, an overlay over a frozen base?"
  [kb]
  (ostore/overlay-record-store? (:records kb)))

;; ---- what the fork wrote, by content ---------------------------------------

(defn own-records
  "The fork's own premises and inert sentexes, ascending by handle: each record of the own
  half that is a premise of the merged KB or holds no TMS node, less a copy of a base record
  equal to it, strength included (an override that changed nothing).  The records a delta
  export writes."
  [kb]
  (let [rs   (:records kb)
        base (:base rs)
        prem (set (p/premise-ids rs))
        tms  (reasoning/tms kb)]
    (into [] (keep (fn [h]
                     (when-let [rec (p/get-sentex rs h)]
                       (when (and (or (contains? prem h) (not (jtms/known-datum? tms h)))
                                  (not= rec (p/get-sentex base h)))
                         rec))))
          (sort (p/sentex-ids (:overlay rs))))))

(defn removed-keys
  "The content keys of the base premises the merged KB holds as no premise: the ones the
  fork retracted."
  [kb]
  (let [rs   (:records kb)
        base (:base rs)]
    (into #{} (keep #(some-> (p/get-sentex base %) ostore/sentex-content))
          (set/difference (set (p/premise-ids base)) (set (p/premise-ids rs))))))

(defn- form-key
  "What a captured form is matched on: its sentence and context."
  [form context]
  [(first (text/peel-form form)) context])

(defn- capture
  "What the fork wrote against its base, read by content before anything moves:
  `:entries`, the text forms of its premises and inert sentexes with the provenance, the
  reference digests and the record of each (`text/premise-entries`), the record only for a
  form one record holds; `:removed`, the content keys of the base premises it retracted.
  `held`, what a stopped rebase's marker keeps (`read-pending`), adds its entries, under
  `:held` too, less each the fork's own forms hold, and its retractions, less each of a
  sentence the fork's own records hold."
  [kb held]
  (let [rs      (:records kb)
        own     (own-records kb)
        [es _]  (text/premise-entries kb own)
        entries (mapv (fn [{:keys [context form handles digests]}]
                        {:form form :context context :digests (or digests [])
                         :provenance (p/get-provenance rs (first handles))
                         :record (when-not (next handles) (p/get-sentex rs (first handles)))})
                      es)
        mine    (into #{} (map #(form-key (:form %) (:context %))) entries)
        kept    (into [] (remove #(mine (form-key (:form %) (:context %)))) (:entries held))
        owned   (into #{} (map ostore/sentex-content) own)]
    {:entries (into entries kept)
     :held    kept
     :removed (into (removed-keys kb) (remove owned) (:removed held))}))

;; ---- replay ------------------------------------------------------------------

(defn- assert-opts
  "The assert opts that carry a record's provenance: its creator, and the rest of the map
  less the store's own entries, the spellings record and the inert mark."
  [prov o]
  (let [extras (dissoc prov :creator :inert integrate/spellings-key)]
    (cond-> (or o {})
      (:creator prov) (assoc :creator (:creator prov))
      (seq extras)    (assoc :provenance extras))))

(defn- content-index
  "`{content handle}` over every sentex `kb` holds."
  [kb]
  (let [rs (:records kb)]
    (into {} (keep #(some-> (p/get-sentex rs %) ostore/sentex-content (vector %)))
          (p/sentex-ids rs))))

(defn- replay!
  "Assert `captured` into `kb`, now over its new base, and return what landed.  The text
  forms go through `text/load-entries!`'s retry rounds, each form's reference digests
  checked (`text/digest-check`); a form still refused is reported under `:refused`, or
  `:unresolved` when a reference names no stored record.  Then each base premise the fork
  retracted that the new base holds is retracted again, and `on-replayed`, when given, is
  called with the record each premise was captured from and its new handle.  `:left` is
  what did not land, in `capture`'s shape: the refused entries, and the retractions of a
  sentence `kb` holds no premise of."
  [kb {:keys [entries removed]} {:keys [assert! assert-inert! retract! on-replayed]}]
  (let [key-of  form-key
        prov-of (into {} (map (fn [{:keys [form context provenance]}]
                                [(key-of form context) provenance]))
                      entries)
        rec-of  (if on-replayed
                  (into {} (keep (fn [{:keys [form context record]}]
                                   (when record [(key-of form context) record])))
                        entries)
                  {})
        refused (volatile! [])
        landed  (volatile! {})]
    (text/load-entries!
     (fn [s c o]
       (let [h (assert! s c (assert-opts (prov-of [s c]) o))]
         (when-let [r (and (integer? h) (rec-of [s c]))] (vswap! landed assoc [s c] [r h]))
         h))
     (fn [s c] (assert-inert! s c))
     (mapv (juxt :form :context :digests) entries)
     (fn [[form context] e]
       (vswap! refused conj {:form form :context context :type (:type (ex-data e))}))
     (text/digest-check kb))
    (let [{unresolved true others false}
          (group-by #(= :unresolved-reference (:type %)) @refused)
          index     (if (seq removed) (content-index kb) {})
          premises  (set (p/premise-ids (:records kb)))
          retracted (into [] (comp (keep index) (filter premises)) (sort-by nm/print-key removed))
          missed    (into #{} (map (juxt :form :context)) @refused)]
      (run! retract! retracted)
      (doseq [[r h] (vals @landed)] (on-replayed r h))
      {:asserted   (- (count entries) (count @refused))
       :refused    (vec others)
       :unresolved (mapv #(dissoc % :type) unresolved)
       :retracted  (count retracted)
       :left       {:entries (filterv #(missed [(:form %) (:context %)]) entries)
                    :removed (into #{} (remove #(contains? premises (index %))) removed)}})))

;; ---- the pending delta -----------------------------------------------------------

(def ^:private pending-file
  "The marker a durable fork's directory holds while a rebase has emptied, or may have
  emptied, its own half and has not yet asserted its writes again."
  "rebase-pending.nippy")

(def ^:private delta-dir
  "The text KB beside the marker, holding the fork's writes as a delta export writes them."
  "rebase-delta")

(def ^:dynamic *phase-hook*
  "A `(fn [phase])` `rebase!` calls at `:emptied`, after the own half is emptied and before
  the base is refilled, and at `:refilled`, after the base is refilled and before the
  writes are asserted again; `finish-pending!` calls it at `:pending`, before it asserts a
  stopped rebase's writes again; or nil.  A test binds it to throw there, which leaves the
  directory as a crash at that point leaves it."
  nil)

(defn- write-marker!
  "Write the marker into `dir`, atomically: the content keys of the retracted base premises,
  each entry's provenance and captured record, and the `held` entries the delta does not
  hold."
  [dir {:keys [entries removed]} held]
  (dfiles/write-nippy-atomic!
   (str (io/file dir pending-file))
   {:removed    removed
    :held       (mapv (juxt :form :context :digests) held)
    :provenance (into {} (map (juxt (juxt :form :context) :provenance)) entries)
    :records    (into {} (keep #(when-let [r (:record %)]
                                  [[(:form %) (:context %)] (codec/encode-sentex r)]))
                      entries)}))

(defn- write-pending!
  "Write `captured` into the durable fork `kb`'s directory `dir`: the fork's own records as
  a delta text KB (`text/write-kb!` over `own-records`, what `export-text! {:delta? true}`
  writes) with each file fsynced, then the marker, holding `captured`'s `:held` entries
  beside them.  The marker is written last, so a directory holding it holds the whole
  delta."
  [kb dir captured]
  (let [d (io/file dir delta-dir)]
    (dfiles/delete-tree! d)
    (let [{:keys [files]} (text/write-kb! kb d {:delta? true} (own-records kb))]
      (run! #(dfiles/fsync-file! (str (io/file d ^String %))) (conj files text/manifest-file))
      (dfiles/fsync-dir! (str d)))
    (write-marker! dir captured (:held captured))))

(defn- read-pending
  "The capture the marker and delta in `dir` hold, in `capture`'s shape, or nil when `dir`
  holds no marker."
  [dir]
  (let [mf (io/file dir pending-file)]
    (when (.exists mf)
      (let [{:keys [removed held provenance records]} (dfiles/read-nippy-file (str mf) {})
            d     (io/file dir delta-dir)
            forms (if (seq (text/kb-files d)) (:entries (text/entries d)) [])]
        {:entries (mapv (fn [[form context digests]]
                          {:form form :context context :digests digests
                           :provenance (get provenance [form context])
                           :record (some-> (get records [form context]) codec/decode-sentex)})
                        (distinct (map (fn [[f c ds]] [f c (or ds [])]) (concat forms held))))
         :removed (set removed)}))))

(defn- keep-pending!
  "Rewrite the marker in `dir` to hold `left` alone, then delete the delta.  A crash between
  the two leaves forms in both, and `read-pending` reads each once."
  [dir left]
  (write-marker! dir left (:entries left))
  (dfiles/delete-tree! (io/file dir delta-dir)))

(defn- clear-pending!
  "Delete the marker in `dir`, then the delta beside it."
  [dir]
  (let [mf (io/file dir pending-file)]
    (when (.exists mf)
      (.delete mf)
      (dfiles/fsync-dir! (str mf)))
    (dfiles/delete-tree! (io/file dir delta-dir))))

(defn pending?
  "Does the durable fork `kb`'s directory hold the marker of a rebase that has not asserted
  the fork's writes again?"
  [kb]
  (boolean (when-let [dir (and (fork? kb) (:dir kb))]
             (.exists (io/file dir pending-file)))))

(defn finish-pending!
  "Assert again the writes a rebase of the durable fork `kb` left in its directory, and
  retract again the base premises it records.  The marker then keeps the forms refused and
  the retractions of a sentence `kb` holds no premise of, the delta is deleted, and the
  marker goes too when it keeps nothing.  Returns `replay!`'s summary with `:kept`, the
  retractions kept; nil when the directory holds no marker.  `fns` are `rebase!`'s."
  [kb fns]
  (when-let [captured (and (pending? kb) (read-pending (:dir kb)))]
    (when-let [hook *phase-hook*] (hook :pending))
    (let [{:keys [left] :as landed} (replay! kb captured fns)
          landed (-> landed (dissoc :left) (assoc :kept (vec (sort-by nm/print-key (:removed left)))))]
      (if (some seq (vals left))
        (keep-pending! (:dir kb) left)
        (clear-pending! (:dir kb)))
      (trove/log! {:level (if (some seq (vals left)) :warn :info)
                   :id    ::pending-replayed
                   :msg   (cond-> (format (str "rebase: %s held the writes of a rebase that did not"
                                               " finish; %,d asserted again, %d refused, %d naming a"
                                               " record no longer held, %d base premises retracted,"
                                               " %d retractions naming no premise")
                                          (:dir kb) (long (:asserted landed))
                                          (count (:refused landed)) (count (:unresolved landed))
                                          (long (:retracted landed)) (count (:kept landed)))
                            (some seq (vals left))
                            (str "; the marker keeps the refused forms and those retractions"
                                 " for the next rebase"))
                   :data  landed})
      landed)))

;; ---- the base ------------------------------------------------------------------

(defn- refill-base!
  "Import the dump at `dir` into the base's stores, as a second KB opened from the opts
  the base was mounted from, which reaches the stores the fork reads through the store
  registries.  The import stores the records, the justifications, the premise marks and
  the index, and recovers nothing (`:belief? :stored`): the fork's belief is rebuilt over
  the merged contents afterwards.  The base KB records the dump's reasoner set."
  [base-opts dir meta {:keys [drop-principal? report-every on-progress]} {:keys [recover reindex]}]
  (let [bkb (kb/open-kb (assoc base-opts :recover? false :reasoners :stored) recover reindex)]
    (p/clear-records! (:records bkb))
    (p/clear-index! (:index bkb))
    (some->> (:reasoners meta) set (kb/record-reasoners! bkb))
    (io-import/import-dump bkb dir (cond-> {:belief? :stored :drop-principal? (boolean drop-principal?)}
                                     report-every (assoc :report-every report-every)
                                     on-progress  (assoc :on-progress on-progress)))))

(defn- refuse-unowned!
  [kb]
  (when-not (:base-opts (:records kb))
    (throw (ex-info (str "this fork's base is the stores of the KB it was forked from, and"
                         " a base refresh writes its base.  Import into that KB, or open the"
                         " fork from opts ({:backend :overlay :base … :overlay …}) so the"
                         " base is the fork's own.")
                    {:type :frozen-base :op "import!"}))))

(defn rebase!
  "Install the export dump at `dir` as fork `kb`'s base, keeping what the fork wrote, and
  return the import's summary with `:rebase` added: `{:asserted n :refused [..]
  :unresolved [..] :retracted n :elapsed-ms n}`.

  The fork's premises, inert sentexes and retractions of base premises are read by content
  first, and a durable fork writes them to its directory as a delta with a marker
  (`write-pending!`).  Then the own half is emptied (`ostore/rebase!`), the dump is imported
  into the base's stores, belief is rebuilt over the merged contents (`recovery/rebuild!`),
  what the fork wrote is asserted again (`replay!`), and the marker is deleted.  A marker
  an earlier rebase left is finished first (`finish-pending!`), and what it keeps joins the
  capture.  `fns` is `{:assert! :assert-inert! :retract! :recover :reindex :on-replayed}`.

  Refused before the first write: a fork whose base arrived as another KB's stores
  (`:frozen-base`), a dump this build does not read, and a dump whose reasoner set `kb`
  does not register (`:reasoner-mismatch`, as `import!` refuses it)."
  [kb dir opts fns]
  (io-import/check-import-opts! opts)
  (when-not (true? (:belief? opts true))
    (throw (ex-info (str ":rebase? rebuilds the fork's belief over the new base, and :belief? "
                         (pr-str (:belief? opts)) " asks for an import that does not")
                    {:type :unknown-option :mismatch :conflict :option :belief?
                     :value (:belief? opts)})))
  (when-not (or (nil? (:on-replayed fns)) (ifn? (:on-replayed fns)))
    (throw (ex-info (str ":on-replayed is called with each replayed record and its handle,"
                         " and " (pr-str (:on-replayed fns)) " is no fn")
                    {:type :unknown-option :mismatch :bad-value :option :on-replayed
                     :value (:on-replayed fns)})))
  (refuse-unowned! kb)
  (let [t0   (System/nanoTime)
        meta (io-import/read-meta dir)
        _    (io-import/check-dump! meta)
        regs (io-import/dump-reasoners kb meta dir opts)
        rs   (:records kb)
        own  (:dir kb)
        hook (or *phase-hook* (fn [_]))]
    (ostore/excluding-readers
     rs
     (fn []
       (finish-pending! kb fns)
       (let [captured (capture kb (when own (read-pending own)))
             _        (when own (write-pending! kb own captured))
             summary  (ostore/rebase!
                       rs
                       (fn []
                         (when-let [fork (mount/kv-backend-of (:index kb))]
                           (okv/clear-raw! fork))
                         (argpass/clear-owed! kb)
                         (hook :emptied)
                         (refill-base! (:base-opts rs) dir meta opts fns)))]
         (hook :refilled)
         (observe/note-change (:clock kb))
         (recovery/rebuild! kb)
         (when regs (kb/add-reasoners! kb regs))
         (let [landed (dissoc (replay! kb captured fns) :left)
               _      (when own (clear-pending! own))
               ms     (long (/ (- (System/nanoTime) t0) 1000000))
               result (assoc landed :elapsed-ms ms)]
           (trove/log! {:level (if (some seq [(:refused landed) (:unresolved landed)]) :warn :info)
                        :id    ::rebased
                        :msg   (format (str "rebase: the base holds %,d sentexes from %s; the fork's"
                                            " %,d writes were asserted again, %d refused, %d naming a"
                                            " record no longer held, %d base premises retracted, in %d ms")
                                       (long (:sentexes summary)) dir (long (:asserted landed))
                                       (count (:refused landed)) (count (:unresolved landed))
                                       (long (:retracted landed)) ms)
                        :data  result})
           (assoc summary :rebase result)))))))

(defn- mint-concluded
  "The handles the justifications among `arrivals` conclude under a mint rule
  (`kb/records-mint-kind`), read off `records`."
  [records arrivals]
  (let [kind (memoize #(kb/records-mint-kind records %))]
    (into #{} (keep #(when-let [j (p/get-justification records %)]
                       (when (kind (:informant j)) (:consequence j))))
          arrivals)))

(defn- follow-ops
  "The `kv-batch` ops that take the fork `kb`'s index from the base it describes to that
  base plus `arrivals`, the handles the base gained.  One scratch layer takes the arrivals'
  sentexes out of the base's index, which then holds what it held before them; the fork's
  own index half goes over that; a second scratch layer indexes the arrivals over the
  result.  The ops are the difference between that and the fork's index at each key a
  scratch layer wrote (`okv/align-ops`).  The re-check index keeps the base's postings."
  [kb arrivals]
  (let [fork   (mount/kv-backend-of (:index kb))
        brs    (:base (:records kb))
        s1     (mem/->MemoryKvBackend (atom {}))
        s2     (mem/->MemoryKvBackend (atom {}))
        before (okv/overlay-kv s1 (:base fork))
        after  (okv/overlay-kv s2 (frozen/frozen-kv (okv/overlay-kv (:overlay fork)
                                                                    (frozen/frozen-kv before))))
        [i1 i2 bidx] (map kv/->KvIndexStore [before after (:base fork)])
        sxs    (into [] (keep #(when-let [sx (p/get-sentex brs %)] [% sx])) arrivals)
        minted (mint-concluded brs arrivals)]
    (doseq [[h sx] (rseq sxs)]
      (p/unindex-sentex! i1 sx h)
      (when (rules/rule? sx)
        (rules/unindex-rule! i1 h (rules/antecedent-keys (:antecedent sx))
                             (rules/consequent-index-pred sx) (rules/consequent-heads sx)
                             (:context sx)))
      (special/unpost-mint! i1 (sx/sentence-of sx) (:context sx) h)
      (tax/retire-stored-supporter! i1 h))
    (doseq [[h sx] sxs]
      (reindex/index-one! i2 sx h)
      (when (contains? minted h) (special/post-mint! i2 (sx/sentence-of sx) (:context sx) h))
      (tax/copy-stored-supporter! bidx i2 h (:context sx)))
    (okv/align-ops fork after [s1 s2])))

(defn- base-handle-of
  "The handle at which the base holds sentex content `[sentence context]`, or nil: the
  candidates at its trie leaf, each checked against the record."
  [brs bidx [s c :as content]]
  (some #(when (= content (some-> (p/get-sentex brs %) ostore/sentex-content)) %)
        (reads/as-stored-leaf bidx (sx/path (sx/sentex s c)))))

(defn- resolve-justifications
  "`{named handle  base handle}` for the named justification handles `hs`: each part of a
  recorded content resolved to its handle (`resolve-content`), then one pass over the base's
  justifications for the one holding them.  A handle absent from the answer departed."
  [rs brs hs resolve-content]
  (let [want (into {} (keep (fn [h]
                              (let [[_ i as c] (ostore/named-content rs h)
                                    r   #(if (vector? %) (resolve-content %) %)
                                    k   [(r i) (mapv r as) (r c)]]
                                (when (and (some? (k 0)) (every? some? (k 1)) (some? (k 2)))
                                  [k h]))))
                   hs)]
    (if (empty? want)
      {}
      (into {} (keep #(when-let [j (p/get-justification brs %)]
                        (when-let [h (want [(:informant j) (vec (:antecedents j)) (:consequence j)])]
                          [h %])))
            (p/justification-ids brs)))))

(defn- resolve-moved
  "`{named handle  base handle or nil}` for each handle the fork `kb` names whose content
  the base no longer holds there (`ostore/moved-handles`): the base handle now holding that
  content, nil when the base holds it nowhere."
  [kb]
  (let [rs    (:records kb)
        brs   (:base rs)
        bidx  (kv/->KvIndexStore (:base (mount/kv-backend-of (:index kb))))
        moved (ostore/moved-handles rs)
        kind  #(first (ostore/named-content rs %))
        r     #(base-handle-of brs bidx %)
        sxs   (into {} (map (fn [h] [h (r (subvec (ostore/named-content rs h) 1))]))
                    (filter #(= :sentex (kind %)) moved))
        jds   (filterv #(= :justification (kind %)) moved)]
    (merge sxs (zipmap jds (repeat nil)) (resolve-justifications rs brs jds r))))

(defn- rewrite-handles
  "`sentence` with each handle `m` maps replaced by its image, canonical (`sx/canon`); nil
  when `m` maps one it names to nil."
  [sentence m]
  (let [gone? (volatile! false)
        image (fn [h] (if (contains? m h) (or (m h) (do (vreset! gone? true) h)) h))
        walk  (fn walk [x] (cond (sx/sentex-handle? x) (sx/sentex-handle (image (sx/handle-id x)))
                                 (sequential? x)       (map walk x)
                                 :else                 x))
        out   (sx/canon (walk sentence))]
    (when-not @gone? out)))

(defn- rewrite-sentex
  "`sx` naming the images `m` gives its handles, or nil when one departed."
  [sx m]
  (let [s (sx/sentence-of sx)]
    (if-not (sx/names-a-handle? s)
      sx
      (when-let [s' (rewrite-handles s m)]
        (if (rules/rule? sx)
          (merge sx (select-keys (sx/sentex s' (:context sx)) [:antecedent :consequent :varmap]))
          (assoc sx :sentence s'))))))

(defn- remap-plan
  "The target state of the fork `kb`'s record half under `m` (`resolve-moved`), as
  `ostore/apply-remap!` takes it.  Each reference to a moved handle follows it.  What
  names a departed handle is dropped, with each fork justification resting on a dropped
  sentence.  docs/overlay.md, \"A base changed below its end\"."
  [kb m]
  (let [rs      (:records kb)
        own     (:overlay rs)
        img     #(if (contains? m %) (m %) %)
        premise (set (p/premise-ids own))
        sxs     (for [h (sort (p/sentex-ids own)) :let [sx (p/get-sentex own h)] :when sx]
                  (let [to (img h) sx' (when to (rewrite-sentex sx m))]
                    {:from h :to (when sx' to) :sx (some-> sx' (assoc :id to))
                     :changed? (or (not= to h) (not (identical? sx sx')))}))
        dropped (into #{} (comp (remove :to) (map :from)) sxs)
        jds     (for [h (sort (p/justification-ids own)) :let [j (p/get-justification own h)] :when j]
                  (let [refs (cons (:consequence j) (:antecedents j))
                        j'   (when (and (not-any? dropped refs) (some? (img h))
                                        (every? some? (map img refs))
                                        (or (not (integer? (:informant j))) (some? (img (:informant j)))))
                               (cond-> (assoc j :id (img h)
                                              :antecedents (mapv img (:antecedents j))
                                              :consequence (img (:consequence j)))
                                 (integer? (:informant j)) (update :informant img)))]
                    {:from h :to (:id j') :rec j' :changed? (not= j j')}))
        writes  (fn [rows rec]
                  (let [rows (filter :changed? rows)]
                    (merge (into {} (map (fn [r] [(:from r) nil])) rows)
                           (into {} (keep (fn [r] (when (:to r) [(:to r) (rec r)]))) rows))))
        moved   (keys m)
        named   (merge (into {} (map (fn [h] [h nil])) moved)
                       (into {} (keep (fn [h] (when-let [to (m h)] [to (ostore/named-content rs h)])))
                             moved))]
    {:sentexes       (writes sxs :sx)
     :justifications (writes jds :rec)
     :premises       (into {} (keep (fn [{:keys [from to changed?]}]
                                      (when (and changed? to (contains? premise from))
                                        [to (p/premise-strength own from)])))
                           sxs)
     :provenance     (merge (into {} (map (fn [h] [h nil])) (concat dropped moved))
                            (into {} (keep (fn [h] (when-let [v (and (m h) (p/get-provenance own h))]
                                                     [(m h) v])))
                                  moved))
     :sets           (into {} (map (fn [[k hs]] [k (into #{} (keep img) hs)]))
                           (ostore/bookkeeping-sets rs))
     :named          named}))

(defn- replay-ops
  "The `kv-batch` ops that take the fork `kb`'s index to the one its rewritten records give
  over its base.  A scratch layer over the base's index takes out each base record the fork
  tombstoned.  It takes in each record the fork minted, as `reindex` posts them, and the
  fork's re-check postings under `m`: a `:exception-index` member and a `:exception-keys`
  key's handle.  The ops make the fork's index equal the scratch layer's at each key
  either one wrote (`okv/align-ops`)."
  [kb m]
  (let [fork  (mount/kv-backend-of (:index kb))
        rs    (:records kb)
        brs   (:base rs)
        s     (mem/->MemoryKvBackend (atom {}))
        src   (okv/overlay-kv s (:base fork))
        [i old] (map kv/->KvIndexStore [src fork])
        img   #(if (contains? m %) (m %) %)
        own   (sort (remove #(p/get-sentex brs %) (p/sentex-ids (:overlay rs))))
        minted (into #{} (keep #(when-let [j (p/get-justification rs %)]
                                  (when (kb/records-mint-kind rs (:informant j)) (:consequence j))))
                     (p/justification-ids (:overlay rs)))]
    (doseq [h (sort (:sx-tombstoned (ostore/bookkeeping-sets rs)))
            :let [sx (p/get-sentex brs h)] :when sx]
      (reindex/unindex-one! i rs (reasoning/taxonomy kb) sx h))
    (doseq [h own :let [sx (p/get-sentex rs h)] :when sx]
      (reindex/index-one! i sx h)
      (when (contains? minted h) (special/post-mint! i (sx/sentence-of sx) (:context sx) h))
      (tax/copy-stored-supporter! old i h (:context sx)))
    (doseq [[k {:keys [added removed tombstoned?]}] (okv/own-deltas (:overlay fork) :exception-index)]
      (when tombstoned? (p/kv-delete src k))
      (doseq [h added :let [h (img h)] :when h] (p/kv-add-to-set src k h))
      (doseq [h removed :let [h (img h)] :when h] (p/kv-remove-from-set src k h)))
    (doseq [[[_ h] {:keys [added removed tombstoned?]}] (okv/own-deltas (:overlay fork) :exception-keys)
            :let [h (img h)] :when h
            :let [k [:exception-keys h]]]
      (when tombstoned? (p/kv-delete src k))
      (run! #(p/kv-add-to-set src k %) added)
      (run! #(p/kv-remove-from-set src k %) removed))
    (okv/align-ops fork src [(:overlay fork) s])))

(defn- remap!
  "Follow a base changed below the fork `kb`'s recorded end (`ostore/remap-owed`).  Resolve
  each moved named handle by content, then record and apply the record half's rewrite.  The
  index ops and the firings of every record the fork holds become a pending catch-up, which
  `follow-base!` applies.  Each step is recorded before it applies.  A fork whose index half
  a `reindex` rebuilt holds a copy of every posting, so its catch-up posts the merged
  records over that copy instead of aligning differences."
  [kb]
  (let [rs   (:records kb)
        fork (mount/kv-backend-of (:index kb))
        m    (or (:m (:plan (ostore/remap-owed rs))) (resolve-moved kb))
        plan (or (:plan (ostore/remap-owed rs))
                 (let [p (assoc (remap-plan kb m) :m m)] (ostore/begin-remap! rs p) p))]
    (ostore/apply-remap! rs plan)
    (ostore/remap-aliases! rs (:m plan))
    (ostore/owe-follow! rs (vec (sort (p/sentex-ids (:overlay rs)))))
    (ostore/begin-follow! rs (if (okv/index-cleared? fork)
                               {:rebuild? true}
                               {:ops (replay-ops kb (:m plan))}))
    (ostore/end-remap! rs)))

(defn- record-all-named!
  "Name every base handle the fork `kb` refers to (`ostore/record-all-named!`).  Those are
  the handles its own records hold or name, the members of its bookkeeping sets, and the
  handles its index half posts or removes (`okv/own-handles`).  An index half `reindex`
  rebuilt names none.  One pass over the fork's own half."
  [kb]
  (let [rs  (:records kb)
        own (:overlay rs)]
    (ostore/record-all-named!
     rs (concat (p/sentex-ids own)
                (mapcat #(some-> (p/get-sentex own %) ostore/named-in-sentex) (p/sentex-ids own))
                (p/justification-ids own)
                (mapcat #(some-> (p/get-justification own %) ostore/named-in-justification)
                        (p/justification-ids own))
                (apply concat (vals (ostore/bookkeeping-sets rs)))
                (let [ix (:overlay (mount/kv-backend-of (:index kb)))]
                  (when-not (okv/index-cleared? ix) (okv/own-handles ix)))))))

(defn firings-owed
  "The base handles whose rule firings the fork `kb` owes (`fire-arrivals!`), or nil."
  [kb]
  (when (fork? kb) (seq (ostore/firings-owed (:records kb)))))

(defn fire-arrivals!
  "Run in the fork `kb` what an assert of each base record `hs` names would run past its
  store and index: a rule's and an `exceptWhen`'s re-check postings, each sentence's
  re-check triggers, then a chaining run from the believed ones and a settle.  Drops the
  owed firings."
  [kb hs]
  (let [rs (:records kb)]
    (doseq [h hs :let [sx (p/get-sentex rs h)] :when sx]
      (cond (rules/rule? sx)                     (special/index-rule-sentex kb h sx)
            (sx/exceptWhen-meta? (:sentence sx)) (special/index-exceptWhen-meta kb sx))
      (special/recheck-on-sentence kb (sx/sentence-of sx)))
    (settle/rechain-seeds kb hs)
    (settle/settle kb)
    (ostore/firings-done! rs)))

(defn- index-overlay [kb]
  (:overlay (mount/kv-backend-of (:index kb))))

(defn- fork-own-handle-with-content
  "A handle in the fork's own index overlay holding sentex content `content`, other than
  `except`, or nil."
  [kb content except]
  (let [own   (:overlay (:records kb))
        raw   (index-overlay kb)
        [s c] content
        pth   (vec (sx/path (sx/sentex s c)))]
    (when raw
      (some (fn [h]
              (when (and (not= h except)
                         (let [sx (p/get-sentex own h)]
                           (and sx (= content (ostore/sentex-content sx)))))
                h))
            (p/kv-members raw [:trie :handles pth])))))

(defn- rewrite-fork-handles!
  "Rewrite the fork's own records and justifications that name handle `f` to name `h`
  instead, moving each affected justification to a new justification id."
  [kb f h]
  (let [rs  (:records kb)
        own (:overlay rs)
        idx (:index kb)
        tms (reasoning/tms kb)
        m   {f h}]
    (doseq [g (sort (p/sentex-ids own))
            :let [sx (p/get-sentex own g)]
            :when (and sx (not= g f) (sx/names-a-handle? (sx/sentence-of sx)))]
      (when-let [sx' (rewrite-sentex sx m)]
        (when (not= (sx/sentence-of sx) (sx/sentence-of sx'))
          (special/disintegrate-sentex! kb sx)
          (p/unindex-sentex! idx sx g)
          (let [r' (assoc sx' :id g)]
            (p/put-sentex own r')
            (p/index-sentex idx r' g)
            (special/integrate-sentex kb r' g)))))
    (let [moved (into []
                      (keep (fn [jid]
                              (when-let [j (p/get-justification own jid)]
                                (let [refs (cons (:consequence j) (:antecedents j))
                                      j'   (cond-> (assoc j
                                                          :antecedents (mapv #(if (= % f) h %) (:antecedents j))
                                                          :consequence (if (= (:consequence j) f) h (:consequence j)))
                                             (integer? (:informant j)) (update :informant #(if (= % f) h %)))]
                                  (when (and (some #(= f %) refs)
                                             (not= j j'))
                                    [jid j])))))
                      (sort (p/justification-ids own)))]
      (doseq [[jid j] moved]
        (let [new-id (p/next-id rs)
              j'     (assoc j :id new-id)]
          (p/put-justification own j')
          (doseq [x (cons (:consequence j') (jtms/rests-on j')) :when (integer? x)]
            (jtms/ensure-node tms x 0))
          (jtms/add-justification tms j')
          (when (jtms/justification tms jid)
            (jtms/drop-justification! tms jid))
          (p/delete-justification! own jid)
          (p/delete-provenance! own jid))))))

(defn- unhide-base-postings!
  "Drop the fork's removal records for the labels and members the new base sentex `sx` at
  `h` posts, so a key a fork emptied shows the base members a later record brings."
  [kb sx h]
  (when-let [fork (mount/kv-backend-of (:index kb))]
    (let [s  (mem/->MemoryKvBackend (atom {}))
          si (kv/->KvIndexStore s)]
      (p/index-sentex si sx h)
      (doseq [[k v] (p/kv-entries s)
              :when (set? v)
              m v]
        (okv/unhide-member! fork k m))))
  nil)

(defn- adopt-duplicate!
  "Move fork handle `f`'s record to base handle `h` as an override and forward `f` to `h`,
  so the fork reads one handle for the sentence and keeps its own handle resolving."
  [kb f h]
  (let [rs   (:records kb)
        own  (:overlay rs)
        idx  (:index kb)
        tms  (reasoning/tms kb)
        osx  (p/get-sentex own f)
        bsx  (p/get-sentex (:base rs) h)
        st   (when (or (some? (:strength osx)) (some? (:strength bsx)))
               (strength/max (or (:strength osx) :default) (or (:strength bsx) :default)))
        prov (p/get-provenance own f)]
    (special/disintegrate-sentex! kb osx)
    (p/unindex-sentex! idx osx f)
    (p/delete-sentex! own f)
    (p/delete-provenance! own f)
    (let [rec' (cond-> (assoc osx :id h) st (assoc :strength st))]
      (p/put-sentex own rec')
      (when st (p/mark-premise own h st))
      (when prov (p/put-provenance own h prov)))
    (ostore/add-alias! rs f h)
    (ostore/name-base-handle! rs h)
    (rewrite-fork-handles! kb f h)
    (jtms/ensure-node tms h 0)
    (when st (jtms/add-premise tms h st))
    (when (jtms/known-datum? tms f) (jtms/retract! tms f))
    (tax/forget-supporter! (reasoning/taxonomy kb) f)
    (tax/forget-supporter! (reasoning/taxonomy kb) h)
    (let [fork (mount/kv-backend-of idx)
          cleared? (and fork (okv/index-cleared? fork))]
      (when cleared? (p/index-sentex idx bsx h))
      (special/integrate-sentex kb bsx h)
      (special/recheck-on-sentence kb (sx/sentence-of bsx))
      (decide/note-candidate! kb bsx true)
      (exc/note-stored! kb bsx true)
      (kb/note-mint-rule-moved! kb bsx)
      (kb/note-engine-rule-moved! kb bsx)
      (tax/cache-installed! (reasoning/taxonomy kb) h)
      (when-not cleared? (unhide-base-postings! kb bsx h)))
    h))

(defn- sync-justification!
  "Reconcile fork TMS justification `jid` with the fork's merged record for it, returning
  the `jtms/drop-justification!` result when one was dropped, else nil."
  [kb jid]
  (let [rs  (:records kb)
        tms (reasoning/tms kb)
        j   (p/get-justification rs jid)
        old (jtms/justification tms jid)]
    (cond
      (nil? j)
      (when old (jtms/drop-justification! tms jid))

      (and old (= old (jtms/graph-just j))) nil

      :else
      (let [r (when old (jtms/drop-justification! tms jid))]
        (if (and (p/get-sentex rs (:consequence j))
                 (every? #(or (not (integer? %)) (p/get-sentex rs %)) (jtms/rests-on j)))
          (do (doseq [x (cons (:consequence j) (jtms/rests-on j)) :when (integer? x)]
                (jtms/ensure-node tms x 0))
              (jtms/add-justification tms j))
          nil)
        r))))

(defn- sweep-result
  "Merge the `:removed-sentexes` and `:removed-justifications` of the results in `rs`."
  [rs]
  {:removed-sentexes (into [] (comp (mapcat :removed-sentexes) (distinct)) (remove nil? rs))
   :removed-justifications (into [] (comp (mapcat :removed-justifications) (distinct)) (remove nil? rs))
   :removed-supports (into [] (comp (mapcat :removed-supports) (distinct)) (remove nil? rs))})

(defn- teardown-swept!
  "Delete each fork-owned record or justification in `result` from the fork overlay and
  index, reversing its special integration; base-owned ones the base already deleted."
  [kb result]
  (let [rs  (:records kb)
        own (:overlay rs)]
    (doseq [r (:removed-sentexes result)]
      (when-let [osx (p/get-sentex own r)]
        (let [base-sx (p/get-sentex (:base rs) r)
              fork (mount/kv-backend-of (:index kb))]
          (observe/keep-before! rs [:sentex r] #(p/get-sentex rs r))
          (ostore/name-base-handle! rs r)
          (when-let [sink integrate/*removed-sink*] (vswap! sink conj osx))
          (p/unindex-sentex! (:index kb) osx r)
          (p/delete-sentex! own r)
          (p/delete-provenance! own r)
          (integrate/sentex-cache-removed! kb osx)
          (when base-sx
            (when fork
              (let [s (mem/->MemoryKvBackend (atom {}))] ; scratch index yields restored counter keys
                (p/index-sentex (kv/->KvIndexStore s) base-sx r)
                (okv/forget-hidden-counters!
                 fork r (into #{} (keep (fn [[k v]] (when (number? v) k))) (p/kv-entries s)))))
            (p/index-sentex (:index kb) base-sx r)
            (special/integrate-sentex kb base-sx r)
            (special/recheck-on-sentence kb (sx/sentence-of base-sx))
            (decide/note-candidate! kb base-sx true)
            (exc/note-stored! kb base-sx true))))
      (swap! (reasoning/refused kb) dissoc r))
    (doseq [jid (:removed-justifications result)]
      (when (p/get-justification own jid)
        (p/delete-justification! own jid)
        (p/delete-provenance! own jid))))
  result)

(defn- cleared-indexed?
  "Does the cleared overlay `fork` hold `sx` at handle `h`?"
  [fork sx h]
  (and fork
       (p/kv-member? (:overlay fork) [:trie :handles (vec (sx/path sx))] h)))

(defn- unindex-cleared!
  "Take `sx` at `h` out of the cleared full index overlay `fork`, when it is there."
  [kb fork sx h]
  (when (cleared-indexed? fork sx h)
    (reindex/unindex-one! (:index kb) (:records kb) (reasoning/taxonomy kb) sx h)))

(defn- apply-events!
  "Apply the base handle deltas `events` to the fork `kb`: reconcile the TMS with the
  base's current records for each touched handle, adopt duplicate sentences, tear down
  swept fork records, then reconcile taxonomy, re-check and settle.  A fork whose own
  index half was cleared by a reindex indexes or unindexes only the handles the events
  touched in its full merged index overlay."
  [kb events]
  (let [rs             (:records kb)
        tms            (reasoning/tms kb)
        base           (:base rs)
        own            (:overlay rs)
        fork           (mount/kv-backend-of (:index kb))
        cleared-index? (boolean (some-> fork okv/index-cleared?))
        follower       (follow/follower-of kb)
        old-token-of   (reduce (fn [m e]
                                 (let [tok (-> e meta :old-token)]
                                   (if (and tok (#{:sx+ :sx- :prem :jd- :jd+} (first e)))
                                     (let [h (second e)]
                                       (if (contains? m h) m (assoc m h tok)))
                                     m)))
                               {} events)
        old-tokens     (into [] (keep #(-> % meta :old-token)) events)
        replaced-hs    (into #{} (keep (fn [e]
                                         (when (and (:replaced? (meta e))
                                                    (= :sx+ (first e)))
                                           (second e))))
                             events)
        old-of         (fn [h] (when follower (follow/old-sentex follower (get old-token-of h))))
        sx-hs  (into [] (comp (filter #(#{:sx+ :sx- :prem} (first %))) (map second) (distinct)) events)
        jd-ids (into [] (comp (filter #(#{:jd+ :jd-} (first %))) (map second) (distinct)) events)
        known  (into {} (map (fn [h] [h (jtms/known-datum? tms h)])) sx-hs)
        results (volatile! [])
        arrivals (volatile! [])
        removed (volatile! [])
        cleaned? (volatile! false)
        cleanup! (fn []
                   (when (and follower (not @cleaned?))
                     (vreset! cleaned? true)
                     (follow/forget-old! follower old-tokens)))]
    (try
      (let [minted (when cleared-index? (mint-concluded rs (concat jd-ids sx-hs)))]
        (if (some #(= [:clear] %) events)
          (do (reindex/reindex kb)
              (recovery/recover kb))
          (do
            (doseq [jid jd-ids]
              (when-let [r (sync-justification! kb jid)]
                (vswap! results conj r)))
            (doseq [h sx-hs]
              (let [base-sx (p/get-sentex base h)
                    merged  (p/get-sentex rs h)
                    own-sx  (p/get-sentex own h)
                    old-sx  (old-of h)
                    dup     (when (and base-sx (nil? own-sx))
                              (fork-own-handle-with-content kb (ostore/sentex-content base-sx) h))]
                (cond
                  (and base-sx (nil? own-sx) dup)
                  (do (adopt-duplicate! kb dup h)
                      (vswap! arrivals conj h))

                  merged
                  (let [base-gone? (and (nil? base-sx) own-sx
                                        (some #(= [:sx- h] %) events))
                        st        (when-not (contains? @(:released rs) h)
                                    (or (:strength merged) (:strength base-sx)))
                        prem?     (some? st)
                        new?      (not (get known h))
                        inert?    (recovery/inert-marked? kb h)]
                    (when base-gone?
                      (when-let [ov fork] (okv/forget-base-member! ov h))
                      (when-not cleared-index?
                        (p/index-sentex (:index kb) own-sx h))
                      (special/integrate-sentex kb own-sx h)
                      (special/recheck-on-sentence kb (sx/sentence-of own-sx))
                      (decide/note-candidate! kb own-sx true)
                      (exc/note-stored! kb own-sx true)
                      (kb/note-mint-rule-moved! kb own-sx)
                      (kb/note-engine-rule-moved! kb own-sx)
                      (tax/cache-installed! (reasoning/taxonomy kb) h))
                    (when new? (checks/force-sentex! kb merged))
                    (cond
                      (and prem? (not inert?)) (jtms/add-premise tms h (or st :default))
                      (and (jtms/premise? tms h) (not prem?)) (jtms/suspend-premise tms h)
                      (and (not inert?) (not (jtms/known-datum? tms h))) (jtms/ensure-node tms h 0))
                    (when (and new? (not base-gone?))
                      (when cleared-index?
                        (p/index-sentex (:index kb) merged h)
                        (when (and (nil? (:strength merged)) (rules/rule? merged))
                          (special/index-rule-sentex kb h merged)))
                      (when-not cleared-index? (unhide-base-postings! kb merged h))
                      (if (:strength merged)
                        (do (special/integrate-sentex kb merged h)
                            (special/recheck-on-sentence kb (sx/sentence-of merged)))
                        (special/derived-sentex-added kb merged h))
                      (decide/note-candidate! kb merged true)
                      (exc/note-stored! kb merged true)
                      (kb/note-mint-rule-moved! kb merged)
                      (kb/note-engine-rule-moved! kb merged)
                      (tax/cache-installed! (reasoning/taxonomy kb) h)
                      (vswap! arrivals conj h))
                    (when (and (contains? replaced-hs h) (not base-gone?))
                      (kb/forget-mint-rules! kb)
                      (kb/forget-engine-rules! kb))
                    (when (and (not cleared-index?) base-sx own-sx
                               (not= (ostore/sentex-content base-sx) (ostore/sentex-content own-sx)))
                      (let [already? (cleared-indexed? fork own-sx h)]
                        (p/unindex-sentex! (:index kb) base-sx h)
                        (when (rules/rule? base-sx)
                          (rules/unindex-rule! (:index kb) h
                                               (rules/antecedent-keys (:antecedent base-sx))
                                               (rules/consequent-index-pred base-sx)
                                               (rules/consequent-heads base-sx)
                                               (:context base-sx))
                          (special/retire-rule-recheck-keys! (:index kb) (:records kb)
                                                             (reasoning/taxonomy kb) h)
                          (rewrite-query/note-consumer! kb :antecedents h false)
                          (rewrite-query/note-consumer! kb :watched h false))
                        (when-not already?
                          (p/index-sentex (:index kb) own-sx h))
                        (when (rules/rule? own-sx)
                          (special/index-rule-sentex kb h own-sx))))
                    (when (and cleared-index? (nil? own-sx) (not base-gone?) old-sx
                               (not= (ostore/sentex-content old-sx) (ostore/sentex-content merged)))
                      (unindex-cleared! kb fork old-sx h)
                      (kb/note-mint-rule-moved! kb old-sx)
                      (kb/note-engine-rule-moved! kb old-sx)
                      (kb/note-mint-rule-moved! kb merged)
                      (kb/note-engine-rule-moved! kb merged)
                      (when-not new?
                        (p/index-sentex (:index kb) merged h)
                        (when (rules/rule? merged)
                          (special/index-rule-sentex kb h merged)))))

                  :else
                  (do
                    (when (and cleared-index? old-sx (nil? own-sx))
                      (unindex-cleared! kb fork old-sx h))
                    (kb/forget-mint-rules! kb)
                    (kb/forget-engine-rules! kb)
                    (when-let [ov (and (nil? base-sx) fork)] (okv/forget-base-member! ov h))
                    (when (and (nil? base-sx) own-sx)
                      (when-not cleared-index?
                        (p/index-sentex (:index kb) own-sx h))
                      (special/integrate-sentex kb own-sx h)
                      (special/recheck-on-sentence kb (sx/sentence-of own-sx))
                      (decide/note-candidate! kb own-sx true)
                      (exc/note-stored! kb own-sx true))
                    (when (and (jtms/known-datum? tms h)
                               (or (jtms/premise? tms h) (empty? (jtms/supports tms h))))
                      (vswap! results conj (jtms/retract! tms h)))
                    (when-let [tx (reasoning/taxonomy kb)]
                      (tax/forget-supporter! tx h))
                    (swap! (reasoning/refused kb) dissoc h)
                    (vswap! removed conj h)))))
            (when cleared-index?
              (doseq [h minted :let [sx (p/get-sentex rs h)] :when sx]
                (special/post-mint! (:index kb) (sx/sentence-of sx) (:context sx) h)))
            (let [result (sweep-result (conj @results nil))
                  jd-removed (into [] (comp (filter #(= :jd- (first %))) (map second)) events)
                  removed-hs (:removed-sentexes result)
                  removed-jids (into [] (distinct) (concat (:removed-justifications result) jd-removed))
                  sx-removed (into [] (comp (filter #(= :sx- (first %))) (map second)) events)
                  old-sxs (into [] (distinct)
                                (keep (fn [h] (when (and (get known h)
                                                         (nil? (p/get-sentex own h)))
                                                (old-of h)))
                                      (concat removed-hs sx-removed)))
                  old-jids (into {} (keep (fn [jid]
                                            (when (nil? (p/get-justification own jid))
                                              (when-let [j (old-of jid)] [jid j]))))
                                 removed-jids)
                  gone (into [] (distinct) (concat (integrate/swept-records kb removed-hs) old-sxs))]
              (let [seeds-v (volatile! nil)
                    rederive-v (volatile! nil)
                    prov-before (into {} (keep (fn [osx]
                                                 (let [h (:id osx)
                                                       pv (p/get-provenance own h)]
                                                   (when pv [h pv]))) old-sxs))]
                (try
                  (doseq [[_ j] old-jids] (p/put-justification own j))
                  (doseq [osx old-sxs] (p/put-sentex own osx))
                  (vreset! seeds-v (special/resubsumption-seeds kb gone removed-jids))
                  (vreset! rederive-v (special/edge-descended-justifications kb gone removed-jids))
                  (special/note-removed-firings! kb removed-jids)
                  (special/retire-unjustified-mints! kb result)
                  (finally
                    (doseq [[jid _] old-jids]
                      (when (p/get-justification own jid) (p/delete-justification! own jid)))
                    (doseq [osx old-sxs]
                      (let [h (:id osx)]
                        (when (p/get-sentex own h)
                          (p/delete-sentex! own h))
                        (if-let [pv (get prov-before h)]
                          (p/put-provenance own h pv)
                          (p/delete-provenance! own h))))))
                (let [seeds @seeds-v
                      rederive @rederive-v]
                  (doseq [osx old-sxs]
                    (integrate/sentex-cache-removed! kb osx))
                  (teardown-swept! kb result)
                  (let [touched (into (set (jtms/touched tms))
                                      (concat sx-hs (mapcat :removed-sentexes [result])))
                        touched (disj touched nil)]
                    (when-let [tx (reasoning/taxonomy kb)]
                      (special/reconcile-belief-change kb touched)
                      (tax/restore-depths tx))
                    (when (seq @removed)
                      (special/recheck-every-exception kb))
                    (let [released (settle/rechain-owed kb @(reasoning/recheck kb))]
                      (when (seq @arrivals)
                        (settle/rechain-seeds kb @arrivals))
                      (settle/settle kb)
                      (let [seed-list (cond-> (vec seeds)
                                        (seq rederive) (into (special/rederive-descended kb rederive)))]
                        (when (seq released) (settle/rechain-exception-rules kb released))
                        (when (seq seed-list)
                          (binding [chain/*report-no-placement?* false]
                            (settle/rechain-seeds kb seed-list)))
                        (when (or (seq released) (seq seed-list))
                          (settle/settle kb)))))))))))
      (catch Throwable t
        (try (cleanup!)
             (catch Throwable t2 (.addSuppressed t t2)))
        (throw t))
      (finally
        (cleanup!))))
  nil)

(defn- apply-deltas!
  "Drain the fork `kb`'s queued base deltas under its rebase lock's write side and
  apply them, looping until the queue is empty."
  [kb _]
  (when-let [f (follow/follower-of kb)]
    (ostore/excluding-readers (:records kb)
                              (fn []
                                (loop []
                                  (when-let [events (seq (follow/drain! f))]
                                    (apply-events! kb events))
                                  (when (seq @(:queue f))
                                    (recur)))))))

(defn set-base-kb!
  "Record `base` as the base KB value of fork `kb`, for `merge!`."
  [kb base]
  (when-let [f (follow/follower-of kb)]
    (follow/set-base-kb! f base))
  kb)

(defn base-of
  "The base KB value fork `kb` was forked from, or nil."
  [kb]
  (follow/base-kb-of kb))

(defn- base-teardown!
  "Tear down what a base network removal `res` swept, as `retract-storage!` does, and
  return `{:seeds :rederive}` for the settle's re-chain."
  [base res retracted]
  (let [rs    (:records base)
        gone  (integrate/swept-records base (:removed-sentexes res) retracted)
        seeds (special/resubsumption-seeds base gone (:removed-justifications res))
        owed  (special/edge-descended-justifications base gone (:removed-justifications res))]
    (special/note-removed-firings! base (:removed-justifications res))
    (doseq [sx gone]
      (integrate/sentex-removed! base sx))
    (doseq [jid (:removed-justifications res)]
      (when (p/get-justification rs jid)
        (p/delete-justification! rs jid)))
    (special/retire-unjustified-mints! base res)
    (when (and retracted (not (some #{retracted} (:removed-sentexes res))))
      (special/note-unpremised! base retracted))
    {:seeds seeds :rederive owed}))

(defn- base-retract-handle!
  "Retract premise `h` in `base` and tear down what its sweep removes."
  [base h]
  (let [rs  (:records base)
        tms (reasoning/tms base)]
    (if (p/get-sentex rs h)
      (do (p/unmark-premise! rs h)
          (base-teardown! base (jtms/retract! tms h) h))
      {:seeds [] :rederive []})))

(defn- base-add-moved!
  "Store fork sentex `osx` at handle `h` in `base` and index it; integrate it unless its
  provenance marks it inert."
  [base h osx prov]
  (let [rs   (:records base)
        idx  (:index base)
        tms  (reasoning/tms base)
        rec  (assoc osx :id h)
        st   (:strength rec)]
    (p/put-sentex rs rec)
    (p/index-sentex idx rec h)
    (let [inert? (and (true? (:inert prov)) (nil? (:strength rec)))]
      (when-not inert?
        (checks/force-sentex! base rec)
        (when st
          (p/mark-premise rs h st)
          (jtms/add-premise tms h st))
        (when-not st (jtms/ensure-node tms h 0))
        (special/integrate-sentex base rec h)
        (special/recheck-on-sentence base (sx/sentence-of rec))
        (decide/note-candidate! base rec true)
        (exc/note-stored! base rec true)
        (kb/note-mint-rule-moved! base rec)
        (kb/note-engine-rule-moved! base rec)
        (tax/cache-installed! (reasoning/taxonomy base) h)))
    (when prov (p/put-provenance rs h prov))
    h))

(defn- base-add-moved-justification!
  "Store fork justification `j` in `base` and add it to `base`'s network."
  [base j]
  (let [rs  (:records base)
        tms (reasoning/tms base)]
    (when-not (p/get-justification rs (:id j))
      (p/put-justification rs j)
      (doseq [x (cons (:consequence j) (jtms/rests-on j)) :when (integer? x)]
        (jtms/ensure-node tms x 0))
      (jtms/add-justification tms j)))
  nil)

(defn- base-apply-override!
  "Apply fork sentex `osx` over the base record at `h`."
  [base h osx prov]
  (let [rs   (:records base)
        idx  (:index base)
        tms  (reasoning/tms base)
        bsx  (p/get-sentex rs h)
        same? (= (ostore/sentex-content osx) (ostore/sentex-content bsx))
        inert? (and (true? (:inert prov)) (nil? (:strength osx)))]
    (if same?
      (if inert?
        (let [r (when (jtms/known-datum? tms h)
                  (when (:strength bsx) (p/unmark-premise! rs h))
                  (jtms/retract! tms h))
              out? (or (nil? r) (not (jtms/raw-in? tms h)))]
          (when r
            (integrate/apply-removals!
             base (update r :removed-sentexes #(vec (remove #{h} %)))))
          (when out?
            (integrate/sentex-cache-removed! base bsx)
            (p/put-sentex rs (assoc osx :id h))
            (when prov (p/put-provenance rs h prov))))
        (let [st (:strength osx)]
          (when (and (some? st) (not= st (:strength bsx)))
            (checks/force-sentex! base (assoc bsx :strength st))
            (p/mark-premise rs h st)
            (jtms/add-premise tms h st))
          (when prov (p/put-provenance rs h prov))))
      (do
        (special/disintegrate-sentex! base bsx)
        (p/unindex-sentex! idx bsx h)
        (when (:strength bsx)
          (p/unmark-premise! rs h)
          (if inert?
            (integrate/apply-removals! base (jtms/retract! tms h))
            (jtms/suspend-premise tms h)))
        (let [rec (assoc osx :id h)
              st  (:strength rec)]
          (p/put-sentex rs rec)
          (p/index-sentex idx rec h)
          (when-not inert?
            (checks/force-sentex! base rec)
            (when st
              (p/mark-premise rs h st)
              (jtms/add-premise tms h st))
            (special/integrate-sentex base rec h)
            (special/recheck-on-sentence base (sx/sentence-of rec))
            (decide/note-candidate! base rec true)
            (exc/note-stored! base rec true)
            (kb/note-mint-rule-moved! base rec)
            (kb/note-engine-rule-moved! base rec)
            (tax/cache-installed! (reasoning/taxonomy base) h))
          (when prov (p/put-provenance rs h prov))))))
  nil)

(defn- base-add-provenance!
  "Write the fork's provenance-only entries and deletions into `base`."
  [base own rs]
  (let [b-r   (:records base)
        wr    (ostore/provenance-written rs)
        tomb  @(:pv-tombstoned rs)]
    (doseq [h (into (set wr) (p/justification-ids own))
            :when (or (contains? wr h) (p/get-justification own h))]
      (when-let [v (p/get-provenance own h)]
        (when-not (and (true? (:inert v)) (jtms/raw-in? (reasoning/tms base) h))
          (p/put-provenance b-r h v))))
    (doseq [h (disj (set tomb) (set wr))]
      (p/delete-provenance! b-r h)))
  nil)

(defn- merge-locked!
  "`merge!`'s body, run under the fork's rebase write side."
  [kb base]
  (let [rs        (:records kb)
        own       (:overlay rs)
        fork      (mount/kv-backend-of (:index kb))
        b-r       (:records base)
        tms       (reasoning/tms base)
        aliases   @(:aliases rs)
        own-sxs   (into [] (keep (fn [h] (when-let [sx (p/get-sentex own h)] [h sx])))
                        (sort (p/sentex-ids own)))
        own-jds   (into [] (keep (fn [j] (when-let [r (p/get-justification own j)] [j r])))
                        (sort (p/justification-ids own)))
        moved     (volatile! [])
        retracted (volatile! 0)
        overrides (volatile! 0)
        seeds     (volatile! [])
        rederive  (volatile! [])]
    (doseq [[h sx] own-sxs]
      (let [prov (p/get-provenance own h)]
        (if (p/get-sentex b-r h)
          (do (base-apply-override! base h sx prov) (vswap! overrides inc))
          (do (base-add-moved! base h sx prov) (vswap! moved conj h)))))
    (doseq [[_ j] own-jds]
      (base-add-moved-justification! base j))
    (base-add-provenance! base own rs)
    (doseq [h (sort @(:sx-tombstoned rs))]
      (when (p/get-sentex b-r h)
        (let [{s :seeds r :rederive} (base-retract-handle! base h)]
          (vswap! seeds into s)
          (vswap! rederive into r)
          (vswap! retracted inc))))
    (doseq [jid (sort @(:jd-tombstoned rs))]
      (when (p/get-justification b-r jid)
        (let [res (jtms/drop-justification! tms jid)]
          (p/delete-justification! b-r jid)
          (let [{s :seeds r :rederive} (base-teardown! base res nil)]
            (vswap! seeds into s)
            (vswap! rederive into r)))))
    (doseq [h (sort @(:released rs))]
      (when (and (not (contains? @(:sx-tombstoned rs) h))
                 (:strength (p/get-sentex b-r h))
                 (not (:strength (p/get-sentex own h))))
        (p/unmark-premise! b-r h)
        (jtms/suspend-premise tms h)))
    (let [touched (into (set (jtms/touched tms)) (concat @moved
                                                         (map first own-sxs)
                                                         @(:sx-tombstoned rs)))
          released (settle/rechain-owed base @(reasoning/recheck base))]
      (special/reconcile-belief-change base touched)
      (tax/restore-depths (reasoning/taxonomy base))
      (settle/settle base)
      (let [seed-list (cond-> (vec @seeds)
                        (seq @rederive) (into (special/rederive-descended base @rederive)))
            seed-list (into seed-list @moved)]
        (when (seq released) (settle/rechain-exception-rules base released))
        (when (seq seed-list)
          (binding [chain/*report-no-placement?* false] (settle/rechain-seeds base seed-list)))
        (settle/settle base)))
    (ostore/rebase! rs (fn []
                         (when fork (okv/clear-raw-keeping-olds! fork))
                         nil))
    (doseq [[f h] aliases] (ostore/add-alias! rs f h))
    {:sentexes (count @moved)
     :justifications (count own-jds)
     :overrides @overrides
     :retracted @retracted}))

(defn merge!
  "Move fork `kb`'s own records into `base` at the handles they hold, apply the fork's
  retractions, releases and overrides to `base`, derive again in `base`, and empty the
  fork's own half so it keeps following its base.  Returns a summary map.  Runs under the
  fork's rebase write side, releasing and reacquiring the thread's read holds when the
  caller already holds the read side."
  [kb base]
  (let [^java.util.concurrent.locks.ReentrantReadWriteLock l
        (some-> (:records kb) :rebase-lock)
        holds (when l (.getReadHoldCount l))]
    (cond
      (nil? l) (merge-locked! kb base)
      (pos? (long holds))
      (let [rl (.readLock l)]
        (dotimes [_ holds] (.unlock rl))
        (try (ostore/excluding-readers (:records kb) #(merge-locked! kb base))
             (finally (dotimes [_ holds] (.lock rl)))))
      :else (ostore/excluding-readers (:records kb) #(merge-locked! kb base)))))

(defn- install-follower!
  "Attach `kb`'s follower to the base record store it mounted over, and give it the
  function that applies its queued deltas."
  [kb]
  (when-let [f (follow/follower-of kb)]
    (follow/install! f kb apply-deltas!)
    (follow/set-old-index! f (mount/kv-backend-of (:index kb)))
    (follow/clear-old! f)
    (follow/set-old-needed! f (constantly true))
    (when-let [base-rec (:base (:records kb))]
      (follow/register! base-rec f)))
  kb)

(defn follow-base!
  "Bring the index of `kb`, a durable fork, to the base its mount accepted.  Apply the step
  a catch-up left pending (`ostore/pending-follow`): its ops, or the merged records posted
  over an index half a `reindex` rebuilt.  Then follow a base changed below its end
  (`remap!`), or record and apply the ops for the records the base gained
  (`ostore/follow-owed`, `follow-ops`).  A fork whose bookkeeping does not name every base
  handle it refers to names them (`record-all-named!`).  `kb/open-kb` calls it first."
  [kb]
  (let [rs   (:records kb)
        fork (mount/kv-backend-of (:index kb))]
    (when (and (ostore/overlay-record-store? rs) (okv/overlay-kv? fork))
      (let [apply! (fn []
                     (let [pending (ostore/pending-follow rs)]
                       (if (:rebuild? pending)
                         (reindex/reindex kb)
                         (p/kv-batch fork (:ops pending)))
                       (ostore/end-follow! rs)))]
        (when (ostore/pending-follow rs) (apply!))
        (if (ostore/remap-owed rs)
          (do (remap! kb) (apply!))
          (when-let [{:keys [arrivals]} (ostore/follow-owed rs)]
            (ostore/begin-follow! rs {:ops (follow-ops kb arrivals)})
            (apply!)))
        (when (and (:durable? rs) (not (ostore/names-complete? rs)))
          (record-all-named! kb)))))
  (install-follower! kb))
