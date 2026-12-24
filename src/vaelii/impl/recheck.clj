;; SPDX-License-Identifier: SSPL-1.0
;; Copyright © 2026 Vaelii LLC and the Vaelii contributors.
(ns vaelii.impl.recheck
  "Narrowing the `exceptWhen` re-check to the firings a trigger can reach: a memory-only
  filter over a queued rule's firings and recorded refusals, run before any level-6
  query, in which every \"cannot tell\" answers keep.  A settle pass reads it through
  `exception-blocked-set` and `released-refusals`.  See docs/exceptions.md, \"Narrowing
  the re-check to the firings a trigger can reach\"."
  (:require [vaelii.impl.chain :as chain]
            [vaelii.impl.except :as exc]
            [vaelii.impl.inherit :as inherit]
            [vaelii.impl.jtms :as jtms]
            [vaelii.impl.naming :as nm]
            [vaelii.impl.progress :as progress]
            [vaelii.impl.protocols :as p]
            [vaelii.impl.provers :as provers]
            [vaelii.impl.resolution :as res]
            [vaelii.impl.rules :as rules]
            [vaelii.impl.sentex :as sx]
            [vaelii.impl.special :as special]
            [vaelii.impl.taxonomy :as tax]
            [vaelii.impl.types.reasoning :as reasoning]))

(defn- peel-negation
  "`s` with every `not` wrapper stripped.  Polarity is dropped: the shape test asks only
  which content a trigger is about."
  [s]
  (if (and (sequential? s) (= 'not (first s)) (= 2 (count s)))
    (recur (second s))
    s))

(defn- literal-shape
  "`[predicate {argument -> count}]` of `lit` with polarity dropped, or nil when `lit` is
  not flat and ground.  The arguments are a multiset, so a symmetric predicate's mirrored
  fact has the same shape."
  [lit]
  (let [body (peel-negation lit)]
    (when (and (sequential? body) (symbol? (nm/functor body)))
      (let [as (nm/args body)]
        (when (and (seq as)
                   (not-any? sequential? as)               ; a nested subterm: cannot tell
                   (not-any? #(and (symbol? %) (sx/variable? %)) as))
          [(nm/functor body) (frequencies as)])))))

(defn- cross-argument-predicate?
  "Can a level-6 prover derive `pred` from content with different arguments?  Then
  argument agreement proves nothing about it, and the caller keeps every candidate.
  True for the closure relations, `disjoint`, the evaluables, a predicate declared
  transitive, reflexive or with an inverse, and one `inherit/declared-about?` names as
  having a preserved argument position.  The property reads are global."
  [kb pred]
  (let [tx (reasoning/taxonomy kb)]
    (or (contains? provers/transitive-predicates pred)
        (contains? provers/evaluable-predicates pred)
        (= 'evaluate pred)
        (= 'disjoint pred)
        (tax/has-prop? tx :transitive pred)
        (tax/has-prop? tx :reflexive pred)
        (seq (tax/inverses-under tx pred))
        (seq (tax/inverses-over tx pred))
        (inherit/declared-about? kb pred))))

(defn- merge-normalizer
  "A `literal -> literal` fn mapping every symbol to its equality-class representative,
  read unscoped, or nil when the partition is empty.  The caller applies it to both sides
  of the shape test."
  [kb]
  (when (tax/merged-term-pred (reasoning/taxonomy kb))
    (fn [lit] (res/representative-term kb nil lit))))

(defn- trigger-shapes
  "The shapes of a rule's queued triggers, or `:all` when the rule was queued
  unconditionally or any trigger has no readable shape.  `norm` is `merge-normalizer`,
  applied here and to the conjunct side alike."
  [triggers norm]
  (if (#{:all :all-rejoin} triggers)
    :all
    (let [ss (map #(literal-shape (cond-> % norm norm)) triggers)]
      (if (some nil? ss) :all (set ss)))))

(defn- reachable-predicates
  "The trigger predicates that can answer the exception conjunct `lit`, whose predicate is
  `pred`: the global `specs` of `pred` for a positive conjunct, and `specs` plus `genls`
  for a negated one, each across `genlInverse` edges too (`rules/signed-reach`), since a
  swapped tuple has the multiset of arguments the shape test compares."
  [kb pred lit]
  (let [tax (reasoning/taxonomy kb)]
    (if (sx/negation? lit)
      (into (rules/signed-reach tax :down pred) (rules/signed-reach tax :up pred))
      (rules/signed-reach tax :down pred))))

(defn- negates-reaches?
  "Can a trigger on the predicate `tp` answer the negated conjunct `lit` on `pred` through
  a `negates` declaration's denial: a tuple of a predicate below one that a declaration
  says negates `pred` or a supertype of it (`tax/negates-over`) answers `(not (pred …))`
  on the same arguments?  The reads are unscoped: a spare candidate re-checks and yields
  nothing, and the re-check reads the rule's own context."
  [kb pred lit tp]
  (let [tax (reasoning/taxonomy kb)]
    (boolean (and (sx/negation? lit) (symbol? tp) (symbol? pred) (tax/negates? tax)
                  (let [ups (tax/genls-global tax tp)]
                    (some (fn [[_ r]] (contains? ups r)) (tax/negates-over tax pred)))))))

(defn- separation-reaches?
  "Can a trigger on the predicate `tp` answer the negated unary conjunct `lit` on `pred`
  through a separation's denial: a membership `(tp x)` of a type a declaration separates
  from `pred` (`tax/pair-separated?`, unscoped, a superset over every reader) answers
  `(not (pred x))` (`res/separation-denials`)."
  [kb pred lit tp]
  (boolean (and (sx/negation? lit) (symbol? tp) (symbol? pred)
                (= 1 (count (nm/args (peel-negation lit))))
                (tax/pair-separated? (reasoning/taxonomy kb) tp pred))))

(defn- edge-reach
  "The terms `seeds` reach over `step`, a term's global closure in one direction with the
  term itself, and over `extra`, a map from a term to the terms a trigger edge joins it
  to in that direction."
  [step extra seeds]
  (loop [acc #{} todo seeds]
    (if-let [fresh (seq (remove acc todo))]
      (let [acc (into acc (mapcat step) fresh)]
        (recur acc (into [] (comp (filter (comp acc key)) (mapcat val)) extra)))
      acc)))

(defn- genl-pair-test
  "When every trigger of `sens` is a `genl` edge or a cover between symbols
  (`tax/installed-edges`), a fn `f` answering whether they can have moved a `genl` pair,
  read off the global closure plus the trigger edges, since one settle can remove several
  edges of one route; each firing kept is asked again from its own placement.  A pair
  moves only with a route through a trigger edge: `(f lower upper)` holds when `lower`
  lies at or below an edge's lower end and `upper` at or above its upper end.  A reflexive
  pair moves only on a term in either reach, which `(f term)` answers.  nil for any other
  trigger set."
  [kb sens]
  (let [per (mapv tax/installed-edges sens)]
    (when (and (seq per) (every? seq per))
      (let [edges (into [] cat per)]
        (when (every? #(every? symbol? %) edges)
          (let [tx    (reasoning/taxonomy kb)
                group (fn [k v] (reduce (fn [m e] (update m (k e) (fnil conj []) (v e))) {} edges))
                lows  (edge-reach #(tax/specs-global tx %) (group second first) (map first edges))
                highs (edge-reach #(tax/genls-global tx %) (group first second) (map second edges))]
            (fn moves?
              ([term] (or (contains? lows term) (contains? highs term)))
              ([lower upper]
               (if (= lower upper)
                 (moves? lower)
                 (and (contains? lows lower) (contains? highs upper)))))))))))

(defn- firing-reachable?
  "Could a trigger of a shape in `shapes` have flipped this firing's block condition?
  `except` is the rule's block literals, each substituted with `bindings` and put through
  `norm` (`merge-normalizer`); one literal whose arguments agree with a trigger's and whose
  `reachable-predicates` hold the trigger's predicate, or whose denial a membership or a
  tuple on it answers (`separation-reaches?`, `negates-reaches?`), is enough.  An
  unreadable literal, or one on a `cross?` predicate, keeps the firing, but a positive
  `genl` literal asks `genl-pair?` when there is one.  `cross?` is
  `cross-argument-predicate?` memoized for the pass, since one of its arms reads the index."
  [kb except bindings shapes cross? norm genl-pair?]
  (boolean
   (some (fn [lit]
           (let [lit' (cond-> (res/substitute lit bindings) norm norm)]
             (if-let [[lp la] (literal-shape lit')]
               (if (and genl-pair? (= 'genl lp) (= 'genl (first lit')) (= 3 (count lit')))
                 (genl-pair? (nth lit' 1) (nth lit' 2))
                 (or (cross? lp)
                     (let [reach (reachable-predicates kb lp lit')]
                       (some (fn [[tp ta]] (and (= la ta)
                                                (or (contains? reach tp)
                                                    (separation-reaches? kb lp lit' tp)
                                                    (negates-reaches? kb lp lit' tp))))
                             shapes))))
               true)))                                    ; unreadable conjunct: keep
         except)))

(defn- firing-test
  "A `bindings -> boolean` fn answering `firing-reachable?` for the block literals
  `except` against the trigger `shapes`, for one rule, or nil when every literal is a
  positive `genl` pair with a constant side `genl-pair?` places on no route.  With no
  equality class (`norm` nil) and every literal flat, on a named predicate `cross?`
  refuses and with a variable argument, a literal agrees with a trigger only when a
  variable of it is bound to a trigger argument.  So the fn first looks each variable up,
  and rejects a firing that binds every one to an atom and none to a trigger argument.
  The rejection costs a lookup per variable, not a substitution per literal."
  [kb except shapes cross? norm genl-pair?]
  (let [args  (into #{} (mapcat (comp keys second)) shapes)
        var?  #(and (symbol? %) (sx/variable? %))
        flat? (fn [lit]
                (let [b (peel-negation lit)]
                  (and (sequential? b) (symbol? (nm/functor b)) (not (var? (nm/functor b)))
                       (not (cross? (nm/functor b)))
                       (not-any? sequential? (nm/args b)) (some var? (nm/args b)))))
        off?  (fn [lit]
                (and genl-pair? (sequential? lit) (= 'genl (first lit)) (= 3 (count lit))
                     (some #(and (symbol? %) (not (var? %)) (not (genl-pair? %))) (rest lit))))
        vars  (when (and (nil? norm) (seq except) (every? flat? except))
                (into [] (comp (mapcat #(nm/args (peel-negation %))) (filter var?) (distinct))
                      except))]
    (cond
      (and (seq except) (every? off? except)) nil
      vars
      ;; a variable left unbound (a query's own) or bound to a compound gives a literal
      ;; the shape test cannot read, so it goes to the full test
      (fn [bindings] (and (some #(let [x (res/substitute % bindings)]
                                   (or (sequential? x) (var? x) (contains? args x)))
                                vars)
                          (firing-reachable? kb except bindings shapes cross? norm genl-pair?)))
      :else
      (fn [bindings] (firing-reachable? kb except bindings shapes cross? norm genl-pair?)))))

(defn withdrawal-marker?
  "Is queued trigger `t` one of `special`'s withdrawal markers rather than a sentence?"
  [t]
  (or (keyword? t) (map? t)))

(defn- blocked-firings
  "The members of `firings` the blocked set holds, walking whichever is smaller."
  [blocked firings]
  (if (< (count blocked) (count firings))
    (filter #(contains? firings %) blocked)
    (filter #(contains? blocked %) firings)))

(defn- support-candidates
  "The members of `firings` of rule `rsx` resting on one of `support`, the handles a
  `::entailment-support` marker names: those among the handles' dependents, or those whose
  justification cites one, whichever walk is smaller."
  [kb rsx firings support]
  (let [tms (reasoning/tms kb)
        rh  (:id rsx)
        deps-n (reduce + 0 (map #(jtms/dependent-count tms %) support))]
    (if (< deps-n (count firings))
      (into #{}
            (comp (mapcat #(jtms/dependents tms %))
                  (filter #(when-let [j (jtms/justification tms %)]
                             (= rh (:informant j)))))
            support)
      (filter (fn [jid]
                (when-let [j (jtms/justification tms jid)]
                  (some #(contains? support %) (:antecedents j))))
              firings))))

(defn- entailment-candidates
  "The firings of rule `rsx` whose `chain/entailment-withdrawn?` answer an `::entailment`
  marker can have moved: the blocked ones, which a satisfiable network releases, and the
  rest only while some network the rule joins on is unsatisfiable
  (`chain/entailment-withdrawable?`) — or all of them when a block literal is on a
  predicate a calculus answers.  A `::entailment-support` marker adds the firings resting
  on one of the handles it names (`support-candidates`), the constraint a replacing source
  removed."
  [kb rsx firings block-lits blocked supports]
  (if (or (chain/entailment-withdrawable? kb rsx)
          (some #(let [b (peel-negation %)]
                   (and (sequential? b) (chain/answered-by-calculus? kb (nm/functor b))))
                block-lits))
    firings
    (let [support (into #{} cat supports)]
      (cond-> (into #{} (blocked-firings @blocked firings))
        (seq support) (into (support-candidates kb rsx firings support))))))

(defn- preserving-candidates
  "The firings of rule `rsx` a `{::preserving s}` marker can have moved: those binding an
  antecedent on a declared predicate to a goal one of the markers' sentences moves
  (`inherit/moved-goal-test`), each also read under the equality representative
  (`merge-normalizer`).  All of them when a sentence has no test or no antecedent is on
  a declared predicate."
  [kb rsx firings sens test-for norm]
  (let [tests (for [s sens, s' (cond-> [s] norm (conj (norm s)))] (test-for s'))
        antes (filterv #(and (sequential? %) (symbol? (nm/functor %))
                             (not= 'not (nm/functor %))
                             (inherit/declared-about? kb (nm/functor %)))
                       (:antecedent rsx))]
    (if (or (empty? antes) (empty? firings) (some nil? tests))
      firings
      (filter (fn [jid]
                (if-let [j (p/get-justification (:records kb) jid)]
                  (some (fn [a]
                          (let [g (res/substitute a (:bindings j))]
                            (some (fn [t] (or (t g) (and norm (t (norm g))))) tests)))
                        antes)
                  false))
              firings))))

(defn- except-candidates
  "The firings of the rule at `rh` resting on a handle of one of `closures`, the
  consequence closures of the targets an `except` moved (`{::except-closure c}`
  markers): read off each handle's dependents, so they cost the closure and not the
  rule's extent."
  [tms rh closures]
  (into #{}
        (comp cat
              (mapcat #(jtms/dependents tms %))
              (filter #(= rh (:informant (jtms/justification tms %)))))
        closures))

(defn- firings-naming
  "The members of `firings` whose recorded bindings name one of the terms `moved`, at
  any depth (`special/names-any?`): a separation marker's moved types, or a merge's
  class.  A firing binds the pair its `disjoint` or `different` antecedent read."
  [kb firings moved]
  (filter (fn [jid]
            (when-let [j (p/get-justification (:records kb) jid)]
              (special/names-any? moved (:bindings j))))
          firings))

(defn- firings-placed-in
  "The members of `firings` whose conclusion is stated in a context of `ctxs`."
  [kb firings ctxs]
  (let [tms (reasoning/tms kb) recs (:records kb)]
    (filter (fn [jid]
              (when-let [j (jtms/justification tms jid)]
                (contains? ctxs (:context (p/get-sentex recs (:consequence j))))))
            firings)))

(defn- preserving-rule?
  "Does the rule record `rsx` carry an antecedent on a predicate a declaration preserves?"
  [kb rsx]
  (boolean
   (some #(and (sequential? %) (seq %)
               (let [f (nm/functor %)]
                 (and (symbol? f) (not= 'not f) (inherit/declared-about? kb f))))
         (:antecedent rsx))))

(defn candidate-sets
  "The justifications a settle pass re-decides, as `{:cands #{jid …} :pres #{jid …}}`.
  `:cands` is `exception-candidates`' set.  `:pres` is the firings a preserving re-check
  (`::special/preserving`) can have covered, or every firing of a rule with a preserved
  antecedent queued `:all` or `:all-rejoin`, for `chain/drop-stale-preserving-firings!`.
  One question memo holds every marker's `moved-goal-test` reads."
  [kb queued]
  (binding [jtms/*reach-memo* (jtms/run-reach-memo (reasoning/tms kb))]
    (exc/with-recheck-memos kb
      (inherit/with-memo
        (let [tms      (reasoning/tms kb)
              cross?   (memoize #(cross-argument-predicate? kb %))
              norm     (merge-normalizer kb)
              blocked  (delay (jtms/blocked tms))
              test-for (memoize #(inherit/moved-goal-test kb %))
              genl-for (memoize #(when-not norm (genl-pair-test kb %)))
              pres     (volatile! #{})
              cands    (into #{}
                             (mapcat (fn [[rh triggers]]
                                       (let [firings (delay (jtms/dependents tms rh))
                                             all?    (#{:all :all-rejoin} triggers)
                                             moved   (when-not all?
                                                       (special/different-rechecked-terms kb rh triggers))
                                             pres-triggers (when-not all?
                                                             (filter #(and (map? %) (::special/preserving %))
                                                                     triggers))
                                             pres-rsx (when (or (seq pres-triggers) all?)
                                                        (p/get-sentex (:records kb) rh))
                                             pres-cands (when pres-rsx
                                                          (cond
                                                            (and all? (preserving-rule? kb pres-rsx)) @firings
                                                            (seq pres-triggers)
                                                            (preserving-candidates
                                                             kb pres-rsx @firings
                                                             (keep ::special/preserving pres-triggers)
                                                             test-for norm)))]
                                         (when pres-cands (vswap! pres into pres-cands))
                                         (cond
                                           (#{:all :all-rejoin} triggers) @firings
                                           moved (firings-naming kb @firings moved)
                                           :else
                                           (let [sens   (remove withdrawal-marker? triggers)
                                                 marks  (filter withdrawal-marker? triggers)
                                                 shapes (when (seq sens) (trigger-shapes sens norm))
                                                 rsx    (or pres-rsx
                                                            (when (or (seq marks) (not= :all shapes))
                                                              (p/get-sentex (:records kb) rh)))
                                                 block-lits (when rsx
                                                              (concat (mapcat rules/watched-literals
                                                                              (apply concat (provers/rule-exceptions kb rh)))
                                                                      (rules/naf-queries rsx)
                                                                      (rules/aggregate-queries rsx)
                                                                      (chain/redecided-negative-antecedents kb rsx)))
                                                 pres-sents (keep ::special/preserving marks)
                                                 seps   (keep ::special/separation marks)]
                                             (cond
                                               (and (seq sens) (or (= :all shapes) (empty? block-lits)))
                                               @firings                       ; nothing to narrow by
                                               (and (seq marks) (nil? rsx)) @firings
                                               :else
                                               (concat
                                                ;; the bindings are on the record: the network keeps only
                                                ;; what belief is computed from (`jtms/graph-just`)
                                                (when-let [reach? (when (seq sens)
                                                                    (firing-test kb block-lits shapes cross? norm
                                                                                 (genl-for sens)))]
                                                  (filter (fn [jid]
                                                            (if-let [j (p/get-justification (:records kb) jid)]
                                                              (reach? (:bindings j))
                                                              false))
                                                          @firings))
                                                (when-let [eq (special/different-moved-terms kb rsx sens)]
                                                  (firings-naming kb @firings eq))
                                                (when (or (some #{::special/entailment} marks)
                                                          (some ::special/entailment-support marks))
                                                  (entailment-candidates kb rsx @firings block-lits blocked
                                                                         (keep ::special/entailment-support marks)))
                                                ;; a computed answer moves with every source the prover
                                                ;; reads, which no argument of the firing names
                                                (when (some #{::special/computed} marks) @firings)
                                                (when (some #{::special/deniable} marks)
                                                  (filter #(chain/guard-owed? kb %) @firings))
                                                (when-let [cs (seq (keep ::special/placed-in marks))]
                                                  (firings-placed-in kb @firings (into #{} cat cs)))
                                                (when (seq seps) (firings-naming kb @firings (into #{} cat seps)))
                                                (when-let [ms (seq (keep ::special/merged marks))]
                                                  (firings-naming kb @firings (into #{} cat ms)))
                                                (when (seq pres-sents) pres-cands)
                                                (except-candidates tms rh (keep ::special/except-closure marks))))))))
                                     queued))]
          {:cands cands :pres @pres})))))

(defn exception-candidates
  "The justifications of the queued rules whose block condition the queued triggers could
  have flipped.  A rule's record is fetched once for a marker or a non-flat trigger, and once
  for a rule queued `:all` or `:all-rejoin` to test for a preserved antecedent.  The block
  literals are the exception conjuncts (`rules/watched-literals`), the NAF inner queries, the
  aggregate bodies and the closed-extent negatives (`chain/redecided-negative-antecedents`,
  docs/naf.md).  A withdrawal marker adds its test's firings (`entailment-candidates`,
  `preserving-candidates`, `except-candidates`, `firings-naming`, `chain/guard-owed?`,
  `firings-placed-in`); `::computed` keeps every firing.  A `different`-only rule's triggers
  narrow to the firings naming the terms they moved (`special/different-rechecked-terms`); a
  `different` guard keeps those naming a moved term (`special/different-moved-terms`).

  One question memo (`inherit/with-memo`) holds every marker's `moved-goal-test` reads:
  markers one settle pass queues share their terms, and a `genl` edge into a broad type
  reads that type's whole reach.  The re-check moves no belief, so the memo needs none."
  [kb queued]
  (:cands (candidate-sets kb queued)))

(defn exception-blocked-set
  "The blocked set after re-deciding, for each of `exception-candidates`' firings,
  whether an `except` hides an antecedent or something the rule carries blocks the firing
  (`chain/justification-excepted?`): a block outside the candidates is carried forward.
  The whole set, since `jtms/set-blocked` replaces rather than adds; the caller adds the
  rule-carried withdrawals.  `cands` is `exception-candidates`' answer for `queued`, when
  the caller holds it."
  ([kb queued] (exception-blocked-set kb queued (exception-candidates kb queued)))
  ([kb _queued cands]
   (let [tms   (reasoning/tms kb)
         held  (into #{} (remove cands) (jtms/blocked tms))]
     (binding [chain/*computed-answer-memo* (volatile! {})
               jtms/*reach-memo* (jtms/run-reach-memo tms)]
       (exc/with-recheck-memos kb
         (with-open [r (progress/start ::exception-blocked "settle: decide the exceptions again" (count cands))]
           (into held
                 (filter (fn [jid]
                           (when-let [j (p/get-justification (:records kb) jid)]
                             (chain/justification-excepted? kb j))))
                 (progress/each r cands))))))))

(defn released-refusals
  "The recorded refusals the queued triggers may have released: `{:free [[rule-handle
  entry] …] :overflow [rule-handle …]}`.  Narrowed as `exception-candidates` narrows
  justifications.  A dead entry is dropped as it is read, and an overflowed rule is named
  for the caller to re-join (docs/exceptions.md, \"A refused firing is remembered as
  bindings\")."
  [kb queued]
  (let [refused @(reasoning/refused kb)]
    (if (empty? refused)
      {:free [] :overflow []}
      (binding [jtms/*reach-memo* (jtms/run-reach-memo (reasoning/tms kb))]
        (exc/with-recheck-memos kb
          (let [cross? (memoize #(cross-argument-predicate? kb %))
                norm   (merge-normalizer kb)]
            (reduce
             (fn [acc [rh triggers]]
               (let [recs (get refused rh)]
                 (cond
                   (nil? recs)        acc
                   (= :overflow recs) (update acc :overflow conj rh)
                   :else
                   (let [seps   (when (set? triggers) (keep ::special/separation triggers))
                         ;; separation markers alone keep the refusals naming a moved type,
                         ;; and a `different`-only rule's triggers those naming a term they moved
                         moved? (if-let [ts (special/different-rechecked-terms kb rh triggers)]
                                  #(special/names-any? ts %)
                                  (when (and (seq seps) (every? ::special/separation triggers))
                                    (partial special/names-any? (into #{} cat seps))))
                         shapes (if (and (set? triggers) (some withdrawal-marker? triggers))
                                  :all             ; a marker keeps every refusal, as `:all` does
                                  (trigger-shapes triggers norm))
                         rsx    (when-not (= :all shapes) (p/get-sentex (:records kb) rh))
                         ;; the three block conditions the record covers, frames peeled
                         ;; as in `exception-candidates`
                         lits   (when rsx
                                  (concat (mapcat rules/watched-literals
                                                  (apply concat (provers/rule-exceptions kb rh)))
                                          (rules/naf-queries rsx)
                                          (chain/redecided-negative-antecedents kb rsx)))]
                     (reduce (fn [acc e]
                               (case (chain/refusal-state kb rh e)
                                 :free (update acc :free conj [rh e])
                                 :dead (do (chain/drop-refusal! kb rh e) acc)
                                 acc))
                             acc
                             (cond
                               moved?      (filter #(moved? (:bindings %)) recs)
                               (seq lits)  (let [reach? (firing-test kb lits shapes cross? norm
                                                                     (when-not norm (genl-pair-test kb triggers)))
                                                 eq     (special/different-moved-terms kb rsx triggers)]
                                             (filter #(or (and reach? (reach? (:bindings %)))
                                                          (and eq (special/names-any? eq (:bindings %))))
                                                     recs))
                               :else       recs))))))
             {:free [] :overflow []}
             queued)))))))
