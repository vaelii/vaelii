;; SPDX-License-Identifier: SSPL-1.0
;; Copyright © 2026 Vaelii LLC and the Vaelii contributors.
(ns vaelii.impl.literal-cache
  "Canonical variable names for a solution cache keyed by a literal, and the
  translation back into the caller's names.  See docs/inference.md, \"The literal
  cache\"."
  (:require [vaelii.impl.caches :as caches]
            [vaelii.impl.observe :as observe]
            [vaelii.impl.sentex :as sx]
            [vaelii.impl.types.reasoning :as reasoning]))

(def ^:private canonical-vars
  "`?0 ?1 …` pre-built and interned.  A literal's variable count is small and the same
  handful of names is rebuilt for every key, so they are shared objects rather than a
  fresh symbol per canonicalization (`sentex/intern-sym`, for the reason the symbol pool
  exists at all)."
  (mapv #(sx/intern-sym (symbol (str "?" %))) (range 32)))

(defn- canonical-var
  "The Nth canonical variable — from the table, or built for a literal with more
  variables than the table holds."
  [n]
  (if (< n (count canonical-vars))
    (nth canonical-vars n)
    (sx/intern-sym (symbol (str "?" n)))))

(defn- has-variable?
  "Does `form` hold a variable outside every `(Quote …)`?  A scan that allocates nothing,
  so the ground case is answered without building the tree-seq a `some` over one would."
  [form]
  (cond
    (sx/variable? form)  true
    (sx/quote-form? form) false
    (sequential? form)   (boolean (some has-variable? form))
    :else                false))

(defn canonicalize
  "`[canonical rename]` for `form`: its variables renamed to `?0 ?1 …` in
  first-occurrence order, and the map from each canonical name back to the caller's.
  Shape is preserved, and a `(Quote …)` form is left as written.  A ground form is
  returned unchanged with an empty `rename`, without allocating."
  [form]
  (if-not (has-variable? form)
    [form {}]
    (let [seen (java.util.HashMap.)                  ; caller's variable -> canonical
          back (volatile! {})]                       ; canonical -> caller's variable
      (letfn [(rn [x]
                (cond
                  (sx/variable? x)
                  (or (.get seen x)
                      (let [v (canonical-var (.size seen))]
                        (.put seen x v)
                        (vswap! back assoc v x)
                        v))
                  (sx/quote-form? x) x
                  (vector? x)     (mapv rn x)
                  (sequential? x) (apply list (map rn x))
                  :else           x))]
        (let [c (rn form)]
          [c @back])))))

(defn- rename-term
  "`t` with every canonical variable `rename` knows about replaced by the caller's name.
  One pass, not a fixpoint: each node is rewritten at most once, so a caller whose own
  goal happens to mention `?0` cannot have its answers rewritten twice.  A `(Quote …)`
  form is stored content and is not renamed."
  [rename t]
  (cond
    (contains? rename t) (get rename t)
    (sx/quote-form? t)   t
    (vector? t)          (mapv #(rename-term rename %) t)
    (sequential? t)      (apply list (map #(rename-term rename %) t))
    :else                t))

(defn rename-bindings
  "A canonical-space solution binding map translated back into the caller's variable
  names, or nil when the translated bindings do not unify.  Identity when `rename` is
  empty.  Each binding is renamed in its key and its value and added through `unify`
  (`res/unify`, passed in because this namespace cannot require it).  See
  docs/inference.md, \"The literal cache\"."
  [unify rename bindings]
  (if (empty? rename)
    bindings
    (reduce-kv (fn [acc k v]
                 (or (unify (get rename k k) (rename-term rename v) acc) (reduced nil)))
               {} bindings)))

(defn rename-matches
  "A seq of `matches-visible` results translated out of canonical space by
  `rename-bindings`, dropping a result whose bindings do not unify.  A result is
  `[handle bindings …]` — some carry a third slot — so only slot 1 is touched and the
  rest is passed through.  Lazy: a consumer taking one match renames one."
  [unify rename ms]
  (if (empty? rename)
    ms
    (keep (fn [m] (some->> (rename-bindings unify rename (nth m 1)) (assoc m 1))) ms)))

;; ---- the cache -----------------------------------------------------------

(def ^:dynamic *enabled*
  "Whether a cached lookup is consulted at all.  Bound false, `matches-visible` is the
  uncached path with no key built and nothing allocated.  A toggle that changes cost and
  not results."
  true)

(def ^:private cache-limit
  "The most entries a KB's cache holds before it is cleared wholesale: evicting one entry
  costs more bookkeeping than the entry saves, and a cache this large is one whose
  queries have moved on."
  4096)

(defn- storing
  "`xs`, with the fully realized answer handed to `store!` when the source runs dry, and
  never if the consumer stops first.  A bounded run (`:max-results`, a deadline, a
  `take`) therefore stores nothing, so the next unbounded ask cannot be served a
  truncated prefix.  See docs/anytime.md."
  [store! xs]
  (let [acc (volatile! [])]
    ((fn step [s]
       (lazy-seq
        (if-let [c (seq s)]
          (do (vswap! acc conj (first c))
              (cons (first c) (step (rest c))))
          (do (store! @acc) nil))))
     xs)))

(defn- marked-seq
  "`xs`, each step of its realization run through `step`."
  [step xs]
  (lazy-seq (when-let [c (step #(seq xs))]
              (cons (first c) (marked-seq step (rest c))))))

(defn lookup
  "The cached value of `k` in the per-KB `cache` atom, or `compute`'s answer on the way
  into it; a nil `cache` computes every time.  The clock is read before `compute` runs,
  and the entry is stored only if the clock has not moved by the time it is complete, so
  a stored entry describes the state its clock value names.  Inside a second-route search
  an answer that read a still-open route question is provisional and is not stored
  (`marked-seq`).  See docs/inference.md, \"The literal cache\"."
  [c cache k compute]
  (if (nil? cache)
    (compute)
    (let [now (observe/change-clock c)
          hit (get @cache k)
          t   (caches/tally-of cache :R1)]
      (if (and hit (== now (long (:clock hit))))
        (do (caches/hit t) (:value hit))
        (let [start   (System/nanoTime)
              mark    caches/*open-mark*
              settled (volatile! true)
              step    (fn [f] (let [[v ok?] (mark f)] (when-not ok? (vreset! settled false)) v))]
          (caches/miss t)
          (storing (fn [v]
                     (caches/spent t start)
                     (when (and hit (caches/tallying?))
                       (caches/compared t (= (:value hit) v)))
                     (when (and @settled (== (observe/change-clock c) now))
                       (swap! cache caches/assoc-bounded
                              (caches/limit-of :literal-matches cache-limit)
                              k {:clock now :value v})))
                   (if mark (marked-seq step (step compute)) (compute))))))))

(defn stats
  "`{:size :limit :hits :misses :clock}` — entries held for `kb`, the bound they are
  cleared wholesale at, `kb`'s hit and miss counts (its tally, `caches/row-tally`), and
  the change clock a fresh lookup would key by."
  [kb]
  (let [{:keys [hits misses]} (caches/tally-map (caches/tally-of (reasoning/matches kb) :R1))]
    {:size   (count @(reasoning/matches kb))
     :limit  (caches/limit-of :literal-matches cache-limit)
     :hits   hits
     :misses misses
     :clock  (observe/change-clock (:clock kb))}))

(defn clear-cache
  "Drop everything `kb` has cached; answers how many entries went.  Not `!`: it destroys
  no knowledge — every entry is derived, and the next read recomputes it.  The hit and
  miss counts stay; `caches/clear-caches` zeroes them when asked to."
  [kb]
  (let [n (count @(reasoning/matches kb))]
    (reset! (reasoning/matches kb) {})
    n))

(caches/register-cache
 {:cache    :literal-matches
  :label    "Literal matches"
  :scope    :kb
  :unit     "literals"
  :limit    (caches/limit-thunk :literal-matches cache-limit)
  :counters :kb
  :note     (str "One literal's visible matches, keyed blind to what the caller named "
                 "its variables. Every entry carries the change clock it was computed "
                 "under, so one mutation anywhere retires the whole cache's usefulness "
                 "at once; past the limit it is cleared wholesale rather than evicted "
                 "entry by entry.")
  :read     (fn [kb] {:entries (count @(reasoning/matches kb))})
  :clear    clear-cache
  :trim     (fn [kb target] (caches/trim-map! (reasoning/matches kb) target))})

(caches/register-derived
 {:id :R1 :label "Literal matches" :cache :literal-matches :kind :cache :keyed-by :literal
  :holds-content? false
  :reads [:index :M1 :T1]
  :retired-by (assoc (caches/on-every :G*) :caches-cleared :W)
  :computed :read :imaged? false :at [[:matches]]
  :live (fn [kb] (let [now (observe/change-clock (:clock kb))]
                   (count (filter #(== now (long (:clock %))) (vals @(reasoning/matches kb))))))
  :note "a stale entry is ignored, not removed, and replaced at its next read"})
