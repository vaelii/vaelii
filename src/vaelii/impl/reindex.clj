;; SPDX-License-Identifier: SSPL-1.0
;; Copyright © 2026 Vaelii LLC and the Vaelii contributors.
(ns vaelii.impl.reindex
  "Rebuilds the index store wholesale from the record store: every family from the stored
  sentexes, and the mint family from the stored justifications.  `core/reindex` runs
  `recover` after it, since the TMS and taxonomy rebuild reads the index (docs/storage.md,
  \"A derived index over durable records\"; docs/indexing.md §7 for a layout change)."
  (:require [vaelii.impl.capabilities :as cap]
            [vaelii.impl.except :as exc]
            [vaelii.impl.kb :as kb]
            [vaelii.impl.observe :as observe]
            [vaelii.impl.overlay.kv :as okv]
            [vaelii.impl.progress :as progress]
            [vaelii.impl.protocols :as p]
            [vaelii.impl.rules :as rules]
            [vaelii.impl.sentex :as sx]
            [vaelii.impl.special :as special]
            [vaelii.impl.summary :as summary]
            [vaelii.impl.taxonomy :as tax]))

(defn index-one!
  "Index one stored sentex `sx` at handle `h` into `index`: its `index-sentex` entries,
  plus, when `sx` is a rule, its rule index entries (`rules/index-rule`).  The re-check
  index is posted once every record is in (`special/post-taxonomy-supporters!`), since a
  rule's keys read the taxonomy.  `reindex` and the importer's inline bulk load call it.
  Returns true iff `sx` is a rule (the caller's rule tally)."
  [index sx h]
  (p/index-sentex index sx h)
  (let [rule? (rules/rule? sx)]
    (when rule?
      (rules/index-rule index h
                        (rules/antecedent-keys (:antecedent sx))
                        (rules/consequent-index-pred sx)
                        (rules/consequent-heads sx)
                        (:context sx)))
    rule?))

(defn unindex-one!
  "Take stored sentex `sx` at handle `h` out of `index`: the mirror of `index-one!` for a
  record or a rule, plus its mint family entry and the taxonomy supporters it posted.  A
  rule leaves the re-check index through `special/retire-rule-recheck-keys!`, which reads
  `records` and the taxonomy `tx` (or a delay of one).  Reads no belief, so a KB whose
  network is not built can take a record out (`vaelii.impl.record-edit`).  An `exceptWhen`
  meta-sentex is not handled: its departure re-posts the predicates its rule's other
  exceptions still watch."
  [index records tx sx h]
  (p/unindex-sentex! index sx h)
  (when (rules/rule? sx)
    (rules/unindex-rule! index h
                         (rules/antecedent-keys (:antecedent sx))
                         (rules/consequent-index-pred sx)
                         (rules/consequent-heads sx)
                         (:context sx))
    (special/retire-rule-recheck-keys! index records tx h))
  (special/unpost-mint! index (sx/sentence-of sx) (:context sx) h)
  (tax/retire-stored-supporter! index h)
  nil)

(defn- mint-conclusions
  "The handles the stored justifications of a mint (`kb/records-mint-kind`) conclude: one
  fetch per stored justification and per distinct rule-handle informant, chunk-hinted as `recover`'s walk is.
  Each justification read folds its digest into `folder`."
  [records folder]
  (with-open [r (progress/start ::read-justifications
                                "reindex: read the justifications"
                                (cap/count-justifications records))]
    (into #{}
          (comp (keep #(do (progress/tick! r) (p/get-justification records %)))
                (map (fn [j] (summary/fold-justification! folder j) j))
                (filter (let [kind (memoize #(kb/records-mint-kind records %))]
                          #(some? (kind (:informant %)))))
                (map :consequence))
          (cap/hinting (cap/justification-prefetcher records) cap/recovery-hint-chunk
                       (p/justification-ids records)))))

(defn- family-index?
  "Does `index` keep the base-summary family itself rather than inherit one?  A fork's own
  index half is an overlay, and the family a mount reads is its base's."
  [index]
  (let [backend (summary/family-backend index)]
    (and backend (not (okv/overlay-kv? backend)))))

(defn reindex
  "Flush the index store and rebuild every entry from the stored sentexes: each record's
  own entries (`index-one!`) and its mint family entry, then the taxonomy's supporter
  families and the re-check index (`special/post-taxonomy-supporters!`).  The mint
  family is read from the stored justifications, walked first, so each mint is posted
  from the record the sentex walk holds.  A plain index also takes the base-summary
  family (`vaelii.impl.summary`), folded from the same two walks.  Returns
  {:sentexes n :rules n}."
  [kb]
  (let [records (:records kb)
        index   (:index kb)
        folder  (summary/folder)
        minted  (mint-conclusions records folder)]
    (p/clear-index! index)
    (kb/forget-mint-rules! kb)
    (kb/forget-engine-rules! kb)
    ;; the index moves wholesale here rather than through the per-sentex choke point, so
    ;; the clock a resident derived structure is keyed by is bumped by hand — as
    ;; `core/clear!` does, and for the same reason
    (observe/note-change (:clock kb))
    (let [counts
          (with-open [r (progress/start ::index-sentexes
                                        "reindex: index the sentexes"
                                        (cap/count-sentexes records))]
            (reduce
             (fn [acc h]
               (progress/tick! r)
               (if-let [sx (p/get-sentex records h)]
                 (do (when (contains? minted h)
                       (special/post-mint! index (sx/sentence-of sx) (:context sx) h))
                     (summary/fold-sentex! folder h sx)
                     (cond-> (update acc :sentexes inc)
                       (index-one! index sx h) (update :rules inc)))
                 acc))
             {:sentexes 0 :rules 0}
             ;; hinted a chunk ahead, unconditionally (docs/storage.md, "The recovery walks
             ;; hint unconditionally")
             (cap/hinting (cap/prefetcher records) cap/recovery-hint-chunk (p/sentex-ids records))))]
      (exc/note-rewritten kb)
      (special/post-taxonomy-supporters! kb)
      (when (family-index? index) (summary/write! index folder))
      counts)))
