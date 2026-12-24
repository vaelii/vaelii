;; SPDX-License-Identifier: SSPL-1.0
;; Copyright © 2026 Vaelii LLC and the Vaelii contributors.
(ns vaelii.impl.summary
  "The base-summary family: the sum of the records' digests in each block of 1,024 handles, the
  handle one above the highest a base holds, and the record count, kept in the base's index
  as each record is written.  A durable fork's mount compares the stored summary with the
  one its bookkeeping recorded, so it reads no base record.  `walk` is the fallback for an
  index holding none.  `SummaryRecords` folds each record's digest as it is stored or
  removed, so the summary is a function of the records, not of their arrival order.
  `current?` refuses a summary short of the records, and the next open that recovers
  rebuilds it.  See docs/overlay.md, \"A base changed below its end\", and docs/indexing.md."
  (:require [vaelii.impl.capabilities :as cap]
            [vaelii.impl.io.fingerprint :as fp]
            [vaelii.impl.overlay.follow :as follow]
            [vaelii.impl.protocols :as p]))

(def block-size
  "How many handles one digest of the base-summary family covers."
  1024)

(defn- block-key [b] [:base-summary b])

(def ^:private end-key [:base-summary :end])
(def ^:private count-key [:base-summary :count])

(defn family-backend
  "The `KvBackend` `index` keeps its families in: a `KvIndexStore`'s backend, or the roots
  backend a columnar index delegates them to."
  [index]
  (or (:backend index) (:roots index)))

(defn digest
  "The digest of record `rec` at handle `h`, `kind` `:sentex` or `:justification`."
  ^long [kind ^long h rec]
  (case kind
    :sentex        (fp/record-hash h rec)
    :justification (fp/justification-hash h rec)))

(defn note!
  "Fold one record's `digest` at handle `h` into the family `backend`: `delta` is 1 for a
  record stored there, -1 for one removed.  One batch writes the block's sum, the record
  count and the content end, which only moves up.  A nil `backend` writes nothing."
  [backend ^long h ^long digest ^long delta]
  (when backend
    (let [k   (block-key (quot h block-size))
          sum (unchecked-add (long (or (p/kv-get backend k) 0))
                             (unchecked-multiply delta digest))
          n   (unchecked-add (long (or (p/kv-get backend count-key) 0)) delta)
          end (long (or (p/kv-get backend end-key) 0))]
      (p/kv-batch backend
                  (cond-> [[:put k sum] [:put count-key n]]
                    (> (inc h) end) (conj [:put end-key (inc h)]))))))

(defn stored
  "The base's stored summary, `{:end :blocks :count}`, or nil when the index holds none.
  `:end` is one above the highest handle a record was stored at, 0 when none was.  `:blocks`
  holds one sum per `block-size` handles below `:end`, and `:count` the records folded in."
  [index]
  (when-let [backend (family-backend index)]
    (when-let [end (p/kv-get backend end-key)]
      (let [end (long end)]
        {:end    end
         :blocks (mapv #(long (or (p/kv-get backend (block-key %)) 0))
                       (range (quot (+ end (dec block-size)) block-size)))
         :count  (long (or (p/kv-get backend count-key) 0))}))))

(defn current?
  "Does `summary` (`read`) describe the records `base` holds now?  Its count against the two
  tallies, which `Tallying` answers without an enumeration on the shipped stores."
  [summary base]
  (and (some? summary)
       (= (long (:count summary))
          (+ (cap/count-sentexes base) (cap/count-justifications base)))))

(defn walk
  "One pass over `base`'s records: `:end`, one above the highest handle it holds (0 when it
  holds none), and `:blocks`, the sum of each record's digest per `block-size` handles
  below `:end`.  The fallback `read` is checked against."
  [base]
  (let [blocks (java.util.HashMap.)
        top    (volatile! -1)
        fold   (fn [h d]
                 (let [h (long h) b (quot h block-size)]
                   (vswap! top max h)
                   (.put blocks b (unchecked-add (long (or (.get blocks b) 0)) (long d)))))
        vec-of (fn [end]
                 (mapv #(long (or (.get blocks %) 0))
                       (range (quot (+ (long end) (dec block-size)) block-size))))]
    (doseq [h (p/sentex-ids base)]
      (when-let [sx (p/get-sentex base h)] (fold h (fp/record-hash h sx))))
    (doseq [h (p/justification-ids base)]
      (when-let [j (p/get-justification base h)] (fold h (fp/justification-hash h j))))
    (let [end (inc (long @top))]
      {:end end :blocks (vec-of end)})))

;; ---- the folder a reindex rebuilds from -----------------------------------

(defn folder
  "An accumulator for `write!`: `fold-sentex!` and `fold-justification!` add a record's
  digest, and `write!` installs the sums."
  []
  (atom {:blocks {} :end 0 :count 0}))

(defn- fold!
  [folder ^long h ^long digest]
  (swap! folder
         (fn [{:keys [blocks end count] :as f}]
           (let [b (quot h block-size)]
             (assoc f
                    :blocks (assoc blocks b (unchecked-add (long (get blocks b 0)) digest))
                    :end    (max (long end) (inc h))
                    :count  (inc (long count)))))))

(defn fold-sentex!
  "Fold the sentex `sx` at handle `h` into `folder`."
  [folder ^long h sx]
  (fold! folder h (fp/record-hash h sx)))

(defn fold-justification!
  "Fold the justification `j`, carrying its handle, into `folder`."
  [folder j]
  (fold! folder (long (:id j)) (fp/justification-hash (:id j) j)))

(defn write!
  "Install `folder` as the family of `index`, in batches of 4,096 blocks and then the end
  and the count.  `reindex` calls it after it clears the index and walks the records."
  [index folder]
  (when-let [backend (family-backend index)]
    (let [{:keys [blocks end count]} @folder]
      (doseq [chunk (partition-all 4096 (sort-by key blocks))]
        (p/kv-batch backend (mapv (fn [[b sum]] [:put (block-key b) sum]) chunk)))
      (p/kv-batch backend [[:put end-key (long end)] [:put count-key (long count)]]))))

;; ---- the record-store wrapper ---------------------------------------------
;; The helpers below appear only as symbols in the quoted method vectors that
;; `summary-record-form` splices into the records, so kondo reads them as unused.

(defn- fold-record!
  [family kind h rec delta]
  (when family
    (note! family (long h) (digest kind (long h) rec) (long delta))))

(defn- stored-before?
  "Has `family` folded a record at handle `h`?  `:end` is one above the highest handle a
  record was stored at, so a handle at or above it holds none.  A nil family holds none."
  [family ^long h]
  (and family (< h (long (or (p/kv-get family end-key) 0)))))

(defn- rollback!
  "Undo a stored record whose family update failed: `restore!` puts the record the write
  replaced back, or deletes the one it stored.  A failure of the undo is added as
  suppressed.  The family may then count a record the store does not hold; its count no
  longer matches the records, and the next open that recovers rebuilds it."
  [^Throwable t restore!]
  (try (restore!)
       (catch Throwable t2 (.addSuppressed t t2)))
  (throw t))

#_{:clj-kondo/ignore [:unused-private-var]}
(defn- put-sentex*
  [inner family s]
  (let [id    (:id s)
        seen? (and id (stored-before? family (long id)))
        old   (when seen? (p/get-sentex inner id))
        h     (p/put-sentex inner s)]
    (try
      (when old (fold-record! family :sentex h old -1))
      (fold-record! family :sentex h (assoc s :id h) 1)
      (if old
        (follow/note-store-removed! inner [:sx+ h] h old)
        (follow/note-store! inner [:sx+ h]))
      h
      (catch Throwable t
        (rollback! t (cond
                       old                  #(p/put-sentex inner (assoc old :id h))
                       (or (nil? id) seen?) #(p/delete-sentex! inner h)
                       ;; the read was skipped on the family's word: delete only our record
                       :else                #(when (= (assoc s :id h) (p/get-sentex inner h))
                                               (p/delete-sentex! inner h))))))))

#_{:clj-kondo/ignore [:unused-private-var]}
(defn- put-justification*
  [inner family j]
  (let [id    (:id j)
        seen? (and id (stored-before? family (long id)))
        old   (when seen? (p/get-justification inner id))
        h     (p/put-justification inner j)]
    (try
      (when old (fold-record! family :justification h old -1))
      (fold-record! family :justification h (assoc j :id h) 1)
      (if old
        (follow/note-store-removed! inner [:jd+ h] h old)
        (follow/note-store! inner [:jd+ h]))
      h
      (catch Throwable t
        (rollback! t (cond
                       old                  #(p/put-justification inner (assoc old :id h))
                       (or (nil? id) seen?) #(p/delete-justification! inner h)
                       :else                #(when (= (assoc j :id h) (p/get-justification inner h))
                                               (p/delete-justification! inner h))))))))

#_{:clj-kondo/ignore [:unused-private-var]}
(defn- delete-sentex*
  [inner family id]
  (let [old (when (stored-before? family (long id)) (p/get-sentex inner id))]
    (when old (fold-record! family :sentex id old -1))
    (p/delete-sentex! inner id)
    (if old
      (follow/note-store-removed! inner [:sx- id] id old)
      (follow/note-store! inner [:sx- id]))))

#_{:clj-kondo/ignore [:unused-private-var]}
(defn- delete-justification*
  [inner family id]
  (let [old (when (stored-before? family (long id)) (p/get-justification inner id))]
    (when old (fold-record! family :justification id old -1))
    (p/delete-justification! inner id)
    (if old
      (follow/note-store-removed! inner [:jd- id] id old)
      (follow/note-store! inner [:jd- id]))))

#_{:clj-kondo/ignore [:unused-private-var]}
(defn- noting-sink
  "`sink`, folding each record it takes into `family` once its handle is known."
  [inner sink family kind]
  (reify
    p/RecordSink
    (write-record! [_ rec]
      (let [h (p/write-record! sink rec)]
        (fold-record! family kind h (assoc rec :id h) 1)
        (follow/note-store! inner (if (= kind :sentex) [:sx+ h] [:jd+ h]))
        h))
    java.io.Closeable
    (close [_] (.close ^java.io.Closeable sink))))

#_{:clj-kondo/ignore [:unused-private-var]}
(defn- delete-sentexes*
  [inner family ids]
  (let [olds (into {} (keep (fn [id]
                              (when-let [old (when (stored-before? family (long id))
                                               (p/get-sentex inner id))]
                                (fold-record! family :sentex id old -1)
                                [id old])))
                   ids)]
    (cap/delete-sentexes inner ids)
    (follow/note-store-removals! inner (mapv (fn [id] [[:sx- id] id (get olds id)]) ids))))

#_{:clj-kondo/ignore [:unused-private-var]}
(defn- delete-justifications*
  [inner family ids]
  (let [olds (into {} (keep (fn [id]
                              (when-let [old (when (stored-before? family (long id))
                                               (p/get-justification inner id))]
                                (fold-record! family :justification id old -1)
                                [id old])))
                   ids)]
    (cap/delete-justifications inner ids)
    (if (seq olds)
      (follow/note-store-removals! inner (mapv (fn [id] [[:jd- id] id (get olds id)]) ids))
      (follow/note-store-all! inner (mapv (fn [id] [:jd- id]) ids)))))

(def ^:private record-methods
  "The `RecordStore` methods the wrapper forwards; the four record writes fold the record's
  digest into the family."
  '[(get-sentex [_ id] (p/get-sentex inner id))
    (get-justification [_ id] (p/get-justification inner id))
    (get-provenance [_ id] (p/get-provenance inner id))
    (sentex-ids [_] (p/sentex-ids inner))
    (justification-ids [_] (p/justification-ids inner))
    (premise-ids [_] (p/premise-ids inner))
    (premise-strength [_ id] (p/premise-strength inner id))
    (next-id [_] (p/next-id inner))
    (put-sentex [_ s] (put-sentex* inner family s))
    (put-justification [_ j] (put-justification* inner family j))
    (delete-sentex! [_ id] (delete-sentex* inner family id))
    (delete-justification! [_ id] (delete-justification* inner family id))
    (put-provenance [_ id prov] (p/put-provenance inner id prov))
    (delete-provenance! [_ id] (p/delete-provenance! inner id))
    (mark-premise [_ id strength] (p/mark-premise inner id strength) (follow/note-store! inner [:prem id]) nil)
    (unmark-premise! [_ id] (p/unmark-premise! inner id) (follow/note-store! inner [:prem id]) nil)
    (clear-records! [_] (p/clear-records! inner) (follow/note-store! inner [:clear]) nil)])

(def ^:private capability-methods
  "The optional capabilities the wrapper answers for any inner store: the `cap/` helpers
  fall back to the enumeration, loop or per-handle write the inner would have had."
  '[p/Tallying
    (sentex-tally [_] (cap/count-sentexes inner))
    (justification-tally [_] (cap/count-justifications inner))
    (a-sentex-id [_] (cap/some-sentex-id inner))
    (a-justification-id [_] (cap/some-justification-id inner))
    (a-premise-id [_] (cap/some-premise-id inner))
    p/Prefetching
    (prefetch-sentexes! [_ ids]
                        (when (satisfies? p/Prefetching inner) (p/prefetch-sentexes! inner ids))
                        nil)
    (prefetch-justifications! [_ ids]
                              (when (satisfies? p/Prefetching inner) (p/prefetch-justifications! inner ids))
                              nil)
    p/HandleReserving
    (reserve-handles! [_ ranges]
                      (if (cap/has? p/HandleReserving inner)
                        (p/reserve-handles! inner ranges)
                        (throw (ex-info (str ":fork-dirs needs a record store that skips the forks' handles,"
                                             " and " (pr-str rkind) " records do not: open the base on"
                                             " :memory or :disk records")
                                        {:type :unknown-backend :mismatch :illegal-position
                                         :axis :records :kind rkind :option :fork-dirs}))))
    p/BulkLoading
    (open-sentex-sink [_ opts]
                      (noting-sink inner (cap/sentex-sink inner opts) family :sentex))
    (open-justification-sink [_ opts]
                             (noting-sink inner (cap/justification-sink inner opts) family :justification))
    p/BulkAnnotating
    (mark-premise-batch [_ id->strength] (cap/mark-premises inner id->strength)
                        (follow/note-store-all! inner (mapv (fn [[id _]] [:prem id]) id->strength)) nil)
    (put-provenance-batch [_ entries] (cap/put-all-provenance inner entries) nil)
    p/BulkDeleting
    (delete-sentex-batch [_ ids] (delete-sentexes* inner family ids) nil)
    (delete-justification-batch [_ ids] (delete-justifications* inner family ids) nil)
    java.io.Closeable
    (close [_] (when (instance? java.io.Closeable inner) (.close ^java.io.Closeable inner)))])

(defn- summary-record-form
  [name imaging?]
  (concat
   (list 'defrecord name '[inner family rkind])
   (list 'p/RecordStore)
   record-methods
   capability-methods
   (when imaging?
     '[p/ImageFingerprinting
       (index-fingerprint [_] (p/index-fingerprint inner))
       (belief-fingerprint [_] (p/belief-fingerprint inner))])))

(defmacro ^:private defsummary-records
  "Define wrapper record `name`.  `imaging?` adds the `ImageFingerprinting` methods, which
  only a store that answers them is wrapped by, so `satisfies?` on the wrapper answers as
  it does on the store."
  [name imaging?]
  (summary-record-form name imaging?))

(defsummary-records SummaryRecords false)
(defsummary-records ImagingSummaryRecords true)

(defn wrap
  "`store`, a KB's record store on record axis `rkind`, with every record write folding the
  record's digest into the base-summary family of `index`.  A store answering
  `ImageFingerprinting` keeps that capability; one that does not is wrapped without it."
  [store index rkind]
  (if (or (instance? SummaryRecords store) (instance? ImagingSummaryRecords store))
    store
    (let [family (family-backend index)]
      (if (satisfies? p/ImageFingerprinting store)
        (->ImagingSummaryRecords store family rkind)
        (->SummaryRecords store family rkind)))))

(defn unwrap
  "The record store `store` wraps, or `store` itself when it wraps none.  A caller reaching
  for a function of a concrete store (the disk store's `slot-fingerprint`) reads through
  it."
  [store]
  (if (or (instance? SummaryRecords store) (instance? ImagingSummaryRecords store))
    (:inner store)
    store))
