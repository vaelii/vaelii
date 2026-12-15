;; SPDX-License-Identifier: SSPL-1.0
;; Copyright © 2026 Vaelii LLC and the Vaelii contributors.
(ns vaelii.impl.rete
  "Incremental forward-chaining match: a TREAT-style alpha network over the reference
  chainer.  `rete-match-pattern` answers a non-trigger antecedent from per-KB alpha
  memories, with the identical result set `res/match-pattern` returns.  See
  docs/inference.md, \"Incremental rule matching\"."
  (:require [vaelii.impl.caches :as caches]
            [vaelii.impl.chain :as chain]
            [vaelii.impl.jtms :as jtms]
            [vaelii.impl.naming :as nm]
            [vaelii.impl.observe :as observe]
            [vaelii.impl.protocols :as p]
            [vaelii.impl.resolution :as res]
            [vaelii.impl.rules :as rules]
            [vaelii.impl.sentex :as sx]
            [vaelii.impl.types.reasoning :as reasoning])
  (:import [java.lang.ref ReferenceQueue WeakReference]))

;; ---- the per-KB alpha registry ------------------------------------------
;; Keyed by KB object identity and holding each KB weakly: an identity `WeakReference`
;; drained through a `ReferenceQueue`, since neither an `IdentityHashMap` (strong keys)
;; nor a `WeakHashMap` (value equality) fits.  Synchronized, because the store observer
;; hooks fire on whichever thread is writing and a racing rehash can spin a reader.  Each
;; alpha is also a registered cache (`:rete-alpha`), rebuilt from the store on next use.
(defonce ^:private ^java.util.Map registry
  (java.util.Collections/synchronizedMap (java.util.HashMap.)))

(defonce ^:private ^ReferenceQueue reg-queue (ReferenceQueue.))

(defn- weak-key
  "A registry key holding `kb` weakly and comparing by object identity.  Its `hashCode` is
  the referent's identity hash, cached so a key whose KB has been collected still lands in
  its bucket to be purged.  Registered with `reg-queue` only when it goes *into* the map;
  a lookup key needs no registration."
  (^WeakReference [kb] (weak-key kb nil))
  (^WeakReference [kb ^ReferenceQueue q]
   (let [h (System/identityHashCode kb)]
     (proxy [WeakReference] [kb q]
       (hashCode [] h)
       (equals [o]
         (or (identical? this o)
             (and (instance? WeakReference o)
                  (let [a (.get ^WeakReference this)]
                    (and (some? a) (identical? a (.get ^WeakReference o)))))))))))

(defn- purge!
  "Drop the entries whose KB has been collected — one queue poll per reclaimed KB, so this
  costs the number reclaimed since the last call rather than the registry's size.  Run
  under `(locking registry)`."
  []
  (loop [] (when-let [r (.poll reg-queue)] (.remove registry r) (recur))))

(defn- alpha-fact-count
  "How many stored facts an alpha holds — the `:all` bucket per functor, summed."
  [alpha]
  (reduce + 0 (map #(count (:all %)) (vals (:by-functor @alpha)))))

(defn- index-functor
  "The functor a fact is bucketed under: the functor of its positive atomic body, so
  a negative fact `(not (parentOf A B))` roots under `parentOf` — exactly as the store's
  predicate extent does, and as a positive antecedent pattern will look for."
  [sentex]
  (nm/functor (sx/body sentex)))

(defn- ground-arg-buckets
  "The `[[pos val] …]` bucket keys a **fact** contributes: one per 1-based argument
  position of its positive body (facts are ground, so every position is a bucket)."
  [sentex]
  (keep-indexed (fn [i a] [(inc i) a]) (nm/args (sx/body sentex))))

(defn- alpha-add* [state sentex h]
  (if (rules/rule? sentex)
    state                                   ; rules are not matched as facts
    (if-let [f (index-functor sentex)]
      (-> (reduce (fn [st k] (assoc-in st [:by-functor f :by-arg k h] sentex))
                  state
                  (ground-arg-buckets sentex))
          (assoc-in [:by-functor f :all h] sentex))
      state)))

(defn- alpha-remove* [state sentex]
  (if (rules/rule? sentex)
    state
    (if-let [f (index-functor sentex)]
      (let [h (:id sentex)]
        (-> (reduce (fn [st k]
                      (update-in st [:by-functor f :by-arg k] dissoc h))
                    state
                    (ground-arg-buckets sentex))
            (update-in [:by-functor f :all] dissoc h)))
      state)))

(defn- sync-from-store!
  "Build `alpha` from every fact currently in `kb`'s record store — the one-time
  backfill so an alpha born after facts already exist still sees them.  Idempotent
  (keyed by id), so re-running it or racing an observer add cannot double-count."
  [kb alpha]
  (swap! alpha
         (fn [state]
           (reduce (fn [st id]
                     (if-let [s (p/get-sentex (:records kb) id)]
                       (alpha-add* st s id)
                       st))
                   state
                   (p/sentex-ids (:records kb))))))

(defn- alpha-for
  "This KB's alpha memories, built (and back-filled from the store) on first use."
  [kb]
  (or (.get registry (weak-key kb))
      ;; Check, put and back-fill are one step: two callers racing here would each build
      ;; an alpha, and the loser's would be handed to its caller and then never updated
      ;; again — the observer hooks maintain whichever one the map holds.  The put stays
      ;; *before* the back-fill so a hook firing during the scan finds the alpha it is
      ;; meant to maintain, and the scan runs under the monitor so nobody is handed a
      ;; half-filled one.  Paid once per KB.
      (locking registry
        (purge!)
        (or (.get registry (weak-key kb))
            (let [a (atom {:by-functor {}})]
              (.put registry (weak-key kb reg-queue) a)
              (sync-from-store! kb a)
              a)))))

;; ---- the observer hooks (installed by `engage!`) ------------------------
;; `engage!` is here because `track!` below it engages before it runs.  Its undo is not:
;; `disengage!` is a no-op while the global switch is on, so it reads `enabled?` and lives
;; with the switch at the foot of the file.

(defn- observe-add [kb sentex h]
  (when-let [a (.get registry (weak-key kb))]  ; only maintain alphas that already exist
    (swap! a alpha-add* sentex h)))

(defn- observe-remove [kb sentex]
  (when-let [a (.get registry (weak-key kb))]
    (swap! a alpha-remove* sentex)))

(defn forget-kb!
  "Drop `kb`'s alpha memories from the registry, and return how many facts the dropped
  alpha held (0 when it held none).  `core/close!` calls this so a released KB's alpha
  goes at once, and it is the `:rete-alpha` cache's `:clear`; the registry also drops a
  KB's entry on its own once the KB is collected (`purge!`), so a caller that never closes
  a KB still does not leak — this is the prompt release, not the only one.  A no-op unless
  the KB has an alpha, so it is safe to call for any backend and any KB, engaged or not."
  [kb]
  (locking registry
    (purge!)
    (let [k (weak-key kb)
          a (.get registry k)
          n (if a (alpha-fact-count a) 0)]
      (.remove registry k)
      n)))

(defn engage!
  "Install the store observers so every alpha stays in step with the fact set.
  Idempotent.  Called by `track!` before it runs, by `enable!` when the switch goes on,
  and directly by the oracle test."
  []
  (when-not (observe/installed?)
    (observe/install! observe-add observe-remove)))

;; ---- the matcher: identical result set to `res/match-pattern` ---------

(defn- candidates
  "The stored facts to unify against `pat` (a canonicalized pattern sentex), read from
  the alpha memories.  A **superset** of `res/match-one`'s trie hits — the same set
  after the identical `unify` filter below — chosen selectively: the smallest bucket
  among the pattern's ground argument positions, or the whole functor extent when the
  pattern binds no argument.  A ground position whose bucket is empty means zero
  matches, which the min naturally returns.  A dotted pattern `(p ?c . ?xs)` keys
  only the positions before the `.` marker."
  [by-functor pat]
  (let [pbody (sx/body pat)                       ; positive atomic body of the pattern
        f     (nm/functor pbody)]
    (cond
      ;; a variable (or absent) functor binds nothing — every fact is a candidate, as
      ;; the trie's wildcard root fan-out is; rare (a variable-predicate antecedent)
      (or (nil? f) (sx/variable? f))
      (mapcat (comp vals :all) (vals by-functor))

      :else
      (let [fb      (get by-functor f)
            ground  (keep-indexed (fn [i a] (when (sx/ground-term? a) [(inc i) a]))
                                  (rest (sx/positional pbody)))]
        (cond
          (nil? fb)      nil
          (empty? ground) (vals (:all fb))
          :else          (->> ground
                              (map #(get-in fb [:by-arg %] {}))
                              (apply min-key count)
                              vals))))))

(defn- match-one-via-alpha
  "The RAM twin of `res/match-one`: same belief filter, same polarity check, same
  context unification (so a wildcard `?ctx` picks up the fact's context into the
  bindings exactly as the reference does).  Only the candidate source differs."
  [kb by-functor sentence context]
  (let [pat (res/kb-sentex kb sentence context)]
    (keep (fn [stored]
            ;; the exceptWhen guard is the reference's too (`res/match-one`): a rule's
            ;; exception meta-sentex is internal bookkeeping, stored Literal and so
            ;; admitted into the alpha memories, and must never surface as a fact
            (when (and (jtms/in? (reasoning/tms kb) (:id stored))
                       (not (sx/exceptWhen-meta? (:sentence stored))))
              (when (= (sx/negative? pat) (sx/negative? stored))
                (when-let [b (res/unify (:context pat) (:context stored)
                                        (res/unify (:sentence pat) (:sentence stored)))]
                  [(:id stored) b]))))
          (candidates by-functor pat))))

(defn- match-pattern-via-alpha
  "The RAM twin of `res/match-pattern`: the functor fans out over its sub-predicate
  (genl spec) closure at **every arity** — a unary type literal over its subtypes, an
  n-ary literal over its predicate-genl specs — and a functor with a singleton closure
  is one raw match, which is the common case.  A variable or absent functor binds
  nothing and fans not at all, as the reference's does.  A **negation** fans its body's
  functor over the genl closure instead, the direction a `genl` edge carries through a
  negation, and rebuilds the `not` around each member."
  [kb by-functor sentence context]
  ;; both fans are the reference matcher's; this twin supplies only the alpha probe.
  (res/fanned-match kb sentence context
                    (fn [s] (res/raw-match-with
                             kb #(match-one-via-alpha kb by-functor % context) s))
                    mapcat))

(defn rete-match-pattern
  "The matcher `chain/*matcher*` is bound to when the network is engaged.  Signature
  and result are `res/match-pattern`'s — `(kb pattern context) -> ([handle bindings] …)`
  — answered from this KB's alpha memories."
  [kb pattern context]
  (match-pattern-via-alpha kb (:by-functor @(alpha-for kb)) pattern context))

;; ---- driving a KB through the network -----------------------------------
;; `enable!` root-binds the matcher for the process; `track!` plus the caller's own
;; `binding` scopes it to one KB.

(defn track!
  "Engage the observers and materialize `kb`'s alpha memories now, so every fact
  `kb` already holds and every one it gains from here is in the memories.  After
  this, any operation on `kb` run under `(binding [chain/*matcher* rete-match-pattern] …)`
  is matched incrementally.  Exposed for tests and for a caller driving one KB
  through the network without flipping the global default."
  [kb]
  (engage!)
  (alpha-for kb)
  nil)

;; ---- the global switch (mirrors plan/*enabled*) -------------------------

(defn enable!
  "Route **all** forward chaining through the incremental matcher by installing it as
  `chain/*matcher*`'s root and engaging the observers.  Off by default: the reference
  matcher is the root, and this is the one switch that replaces it globally.  The
  oracle and the whole suite run through it (`VAELII_RETE=1 lein test`)."
  []
  (engage!)
  (alter-var-root #'chain/*matcher* (constantly rete-match-pattern)))

(defn enabled?
  "Is the incremental matcher currently installed as the global default?"
  []
  (identical? chain/*matcher* rete-match-pattern))

(defn disengage!
  "Uninstall the observers and drop every alpha, so the store choke points do nothing
  extra and the reference path is exactly as before.  A **no-op while the matcher is
  the global default** (`enable!`): a caller that merely `track!`ed one KB must not
  tear the network out from under a globally-enabled engine.

  The undo of `engage!`, and placed here rather than beside it because that no-op is the
  whole of its contract: it reads `enabled?`, which reads the matcher defined above."
  []
  (when-not (enabled?)
    (observe/uninstall!)
    (.clear registry)))

(defn disable!
  "Restore the reference trie matcher and drop the observers/alphas."
  []
  (alter-var-root #'chain/*matcher* (constantly res/match-pattern))
  (disengage!))

;; ---- the alpha memories as a registered cache ---------------------------
;; Rebuilt from the store on next use (`alpha-for` back-fills), so a drop costs a rebuild
;; and never an answer — the memory-pressure guard may take one, and `:trim` drops the
;; whole alpha rather than a slice, because a partial one would miss the facts it dropped.
(caches/register-cache
 {:cache    :rete-alpha
  :label    "Rete alpha memories"
  :scope    :kb
  :unit     "facts"
  :limit    nil
  :counters nil
  :note     (str "The RAM fact index the incremental matcher reads (opt-in: VAELII_RETE=1 "
                 "or rete/track!) — stored facts grouped by functor and argument value, "
                 "one set per tracked KB. Rebuilt from the store on next use, so it is "
                 "dropped rather than trimmed; released by core/close! and reclaimed when "
                 "the KB is collected.")
  :read     (fn [kb] {:entries (if-let [a (.get registry (weak-key kb))]
                                 (alpha-fact-count a)
                                 0)})
  :clear    (fn [kb] (forget-kb! kb))
  :trim     (fn [kb _target] (forget-kb! kb))})

(caches/register-derived
 {:id :R9 :label "Rete alpha memories" :cache :rete-alpha :kind :cache :keyed-by :functor
  :holds-content? false
  :reads [:records]
  :retired-by {:stored :K :removed :K :respelled :K :closed :W :caches-cleared :W :recover :R}
  :computed :write :imaged? false :var #'registry
  :value (fn [kb] (some-> (.get registry (weak-key kb)) deref))
  :note "facts by functor and argument, kept through the store hooks; present only with `VAELII_RETE=1` or `track!`"})
