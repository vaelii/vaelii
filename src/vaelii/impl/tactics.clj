;; SPDX-License-Identifier: SSPL-1.0
;; Copyright © 2026 Vaelii LLC and the Vaelii contributors.
(ns vaelii.impl.tactics
  "The node engine's search policy: one additive estimate whose terms carry signs a
  tactician picks, so `vaelii.impl.inference` searches breadth-first, depth-first or
  best-first with one driver.  Every complete tactician returns the same answer set.  See
  docs/inference.md."
  (:require [vaelii.impl.plan :as plan]
            [vaelii.impl.provers :as provers]
            [vaelii.impl.resolution :as res]
            [vaelii.impl.sentex :as sx]))

(def literal-ceiling
  "The most any one literal may contribute to the base term.  The index model answers a
  large finite number for a literal it cannot bound; clamping per literal keeps the base
  term comparable with the sign terms."
  1000000)

;; ---- the base term -------------------------------------------------------

(defn solved-form
  "The node's conjunction as it will actually be solved, paired with each literal's
  remaining rewriting allowance.  A node's literals already carry every unifier taken."
  [{:keys [literals]}]
  (into []
        (comp (remove #(res/rule-head-step? (:sentence %)))
              (map (fn [{:keys [sentence depth]}] [sentence (long depth)])))
        literals))

;; `backchain-estimate` is recursive, so it stands ahead of the base term that consults it.

(defn- goal-cost
  "What the index model expects `goal` to match, clamped."
  [kb goal context]
  (min literal-ceiling (long (plan/est-matches kb goal #{} {:context context}))))

(defn backchain-estimate
  "What proving `goal` through the rules that conclude it is expected to cost, or **nil**
  when no rule concludes it.  The index costs a rule-only predicate at zero, so this costs
  the candidates instead: `:first` takes the min, `:all` the sum.  Recursive and opt-in
  (`:estimate-backchain?`), bounded by `:depth` and capped at a repeated goal
  (`res/goal-key`)."
  ([kb goal context] (backchain-estimate kb goal context {}))
  ([kb goal context {:keys [aggregate depth seen] :or {aggregate :first depth 2 seen #{}}}]
   (let [k (res/goal-key goal)]
     (when (and (pos? (long depth))
                (sequential? goal)
                (not (sx/deferred-literal? goal))
                (not (contains? seen k)))
       (let [seen' (conj seen k)
             cost  (fn [{:keys [antecedents consequent]}]
                     (when-let [b (first (res/subsuming-unifiers kb goal consequent res/no-bindings context))]
                       (reduce (fn [acc a]
                                 (let [g (res/substitute a b)]
                                   (+ acc (or (backchain-estimate
                                               kb g context
                                               {:aggregate aggregate
                                                :depth     (dec (long depth))
                                                :seen      seen'})
                                              (goal-cost kb g context)))))
                               0 antecedents)))
             costs (keep cost (provers/candidate-rules kb goal context))]
         (when (seq costs)
           (min literal-ceiling
                (long (case aggregate
                        :all (reduce + 0 costs)
                        (reduce min costs))))))))))

(defn base-estimate
  "The estimate's **base term**: `plan/explain` summed, so each literal is estimated
  under the variables the literals ahead of it bind.  With `:estimate-backchain?` set, a
  literal that still has allowance is costed through its concluding rules instead."
  [kb node context strat]
  (let [pairs (solved-form node)
        bc    (:estimate-backchain? strat)
        room  (when bc
                (reduce (fn [m [s d]] (update m s (fnil max 0) d)) {} pairs))]
    (reduce (fn [acc {:keys [goal est-matches]}]
              (+ acc (min literal-ceiling
                          (long (or (when (and bc (pos? (long (get room goal 0))))
                                      (backchain-estimate kb goal context
                                                          {:aggregate bc
                                                           :depth (:backchain-depth strat 2)}))
                                    est-matches)))))
            0
            (plan/explain kb (mapv first pairs) context))))

;; ---- the tacticians ------------------------------------------------------

(def tacticians
  "A tactician is a pair of signs and a child bias, nothing more.

    :cost                  the cheapest conjunction first, and nothing else
    :budget-first          the node with the most rewriting allowance left
    :ground-first          the node closest to having spent it — the default
    :breadth-first         level order over the search tree
    :depth-first           the deepest node first — a dive
    :removal-first         a productive node's children sink
    :transformation-first  a productive node's children rise

  The last two act through `child-bias`.  All seven are complete.  See docs/inference.md."
  {:cost                 {:depth-sign  0 :tree-sign  0 :motivation  0}
   :budget-first         {:depth-sign -1 :tree-sign  0 :motivation  0}
   :ground-first         {:depth-sign  1 :tree-sign  0 :motivation  0}
   :breadth-first        {:depth-sign  0 :tree-sign  1 :motivation  0}
   :depth-first          {:depth-sign  0 :tree-sign -1 :motivation  0}
   :removal-first        {:depth-sign  0 :tree-sign  0 :motivation  1}
   :transformation-first {:depth-sign  0 :tree-sign  0 :motivation -1}})

(def defaults
  "The strategy a session runs under when a caller names none: `:ground-first`, on the
  measurement (`lein bench-tactics`).  The weights are large next to a typical base term
  on purpose: a sign that only broke ties would not be a strategy.  It carries
  `:ground-first`'s three signs, so it is itself a normalized strategy."
  (merge (:ground-first tacticians)
         {:tactician           :ground-first
          :size-penalty        4
          :depth-weight        1000
          :tree-weight         1000
          :breadth-bias        1.0
          :motivation-weight   1000000000
          :first-result?       false
          :estimate-backchain? false
          :backchain-depth     2}))

(defn strategy
  "Normalize `s` — a tactician keyword, a full or partial strategy map, or nil — into the
  map the engine reads.  An explicit sign in the map overrides the tactician's, so a
  caller may name a tactician and then bend one term of it."
  [s]
  (let [m (cond (nil? s) {} (keyword? s) {:tactician s} :else s)
        t (get m :tactician (:tactician defaults))]
    (if-let [signs (get tacticians t)]
      (merge defaults signs m {:tactician t})
      (throw (ex-info (str "no such tactician: " (pr-str t) " — want one of "
                           (pr-str (vec (sort (keys tacticians)))))
                      {:type :unknown-tactician :tactician t
                       :known (vec (sort (keys tacticians)))})))))

(defn with-tactician
  "`strat` re-pointed at tactician `t`: `t`'s signs replace whatever signs `strat`
  carries, and every other weight the caller set is kept.  `strategy` cannot do this: an
  explicit sign overrides the tactician's, so re-normalizing a normalized strategy under
  a new `:tactician` would keep the old ordering under the new name.  The result is a
  fixed point of `strategy`."
  [strat t]
  (if-let [signs (get tacticians t)]
    (merge strat signs {:tactician t})
    (throw (ex-info (str "no such tactician: " (pr-str t) " — want one of "
                         (pr-str (vec (sort (keys tacticians)))))
                    {:type :unknown-tactician :tactician t
                     :known (vec (sort (keys tacticians)))}))))

(defn complete?
  "Does this strategy return the whole answer set?

  Every tactician only reorders, so the answer is yes unless `:first-result?` is on —
  the one mode that stops the search rather than steering it."
  [strat]
  (not (:first-result? strat)))

;; ---- the estimate --------------------------------------------------------

(defn estimate
  "What `node` is expected to cost, under `strat`.  Lower pops first.

  Runs once per node, at enqueue: that is why `:estimate-backchain?` is off by default."
  [kb strat node]
  (let [{:keys [size-penalty depth-weight tree-weight breadth-bias depth-sign tree-sign]} strat
        lits (:literals node)
        sumd (reduce (fn [acc l] (+ acc (long (:depth l)))) 0 lits)]
    (long (+ (base-estimate kb node (:context node) strat)
             (* (long size-penalty) (count lits))
             (* (long depth-sign)
                (Math/round (* (double depth-weight) (double breadth-bias) (double sumd))))
             (* (long tree-sign) (long tree-weight) (long (:tree-depth node)))))))

(defn estimate-breakdown
  "The terms `estimate` sums, itemized: the per-literal `plan/explain` costs, the size,
  depth and tree terms, and the total.  With `:estimate-backchain?` set, `:base` costs an
  allowance-carrying literal through its concluding rules, so the summed per-literal costs
  and `:base` may differ; `:base` is authoritative."
  [kb strat node]
  (let [{:keys [size-penalty depth-weight tree-weight breadth-bias depth-sign tree-sign]} strat
        ctx   (:context node)
        pairs (solved-form node)
        sumd  (reduce (fn [acc [_ d]] (+ acc (long d))) 0 pairs)
        base  (long (base-estimate kb node ctx strat))
        size  (* (long size-penalty) (count pairs))
        dep   (* (long depth-sign)
                 (Math/round (* (double depth-weight) (double breadth-bias) (double sumd))))
        tree  (* (long tree-sign) (long tree-weight) (long (:tree-depth node)))]
    {:literals      (mapv (fn [{:keys [goal est-matches block isolated? deferred? recursive?]}]
                            {:sentence   goal
                             :cost       (min literal-ceiling (long est-matches))
                             :block      block
                             :isolated?  (boolean isolated?)
                             :deferred?  (boolean deferred?)
                             :recursive? (boolean recursive?)})
                          (plan/explain kb (mapv first pairs) ctx))
     :sum-allowance sumd
     :base          base
     :size-penalty  size
     :depth-term    dep
     :tree-term     tree
     :total         (+ base size dep tree)}))

(defn child-bias
  "The additive bias this node's children carry into the frontier — zero unless the
  tactician has an opinion about a node that already produced answers.

  A large additive number rather than a reordering: `+bias` sinks a child behind the
  frontier, `−bias` hoists it.  Complete either way.  See docs/inference.md."
  [strat productive?]
  (if productive?
    (* (long (:motivation strat)) (long (:motivation-weight strat)))
    0))

;; ---- choosing one without a caller ---------------------------------------

(defn- functor [goal] (when (and (sequential? goal) (seq goal)) (first goal)))

(defn auto-strategy
  "Picks a tactician (or `:portfolio`) from the goal list and the predicate's
  concluding-rule count: no allowance → `:cost`; a conjunction or a literal several rules
  conclude → `:portfolio`; a single literal with one route → `:depth-first`.  Opt-in
  (`:auto?`)."
  [kb goals context depth]
  (let [goals (vec goals)
        f     (functor (first goals))]
    (cond
      (zero? (long depth))  :cost
      (not= 1 (count goals)) :portfolio
      (and f (not (sx/variable? f))
           (> (count (res/concluding-rule-handles kb f context)) 1)) :portfolio
      :else :depth-first)))
