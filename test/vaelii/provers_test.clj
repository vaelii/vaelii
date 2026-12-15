;; SPDX-License-Identifier: SSPL-1.0
;; Copyright © 2026 Vaelii LLC and the Vaelii contributors.
(ns vaelii.provers-test
  "The pluggable prover query engine (v/ask): transitivity, disjointness, `different`
  (the unique-name assumption, ground only), facts, rules, and the query plan with
  per-prover estimates."
  (:require [clojure.test :refer [deftest is testing use-fixtures]]
            [vaelii.core :as v]
            [vaelii.impl.decide.argument :as argument]
            [vaelii.impl.plan :as plan]
            [vaelii.impl.provers :as provers]
            [vaelii.impl.resolution :as res]
            [vaelii.impl.sentex :as sx]
            [vaelii.impl.taxonomy :as tax]
            [vaelii.impl.types.prover :as prover-types]
            [vaelii.impl.types.reasoning :as reasoning]
            [vaelii.test-util :as tu]))

(use-fixtures :each (tu/neutral-fresh tu/fresh))

(tu/deftest-kb transitivity-prover-answers-genl
  (let [dog (tu/tmp-type) mammal (tu/tmp-type) animal (tu/tmp-type)]
    (v/assert kb (list 'genl dog mammal)  'CxUniverse)
    (v/assert kb (list 'genl mammal animal) 'CxUniverse)
    (testing "supertype query returns the full transitive closure, not just direct edges"
      (let [ys (set (map #(get % '?y) (v/ask kb (list 'genl dog '?y) 'CxUniverse)))]
        (is (contains? ys mammal))
        (is (contains? ys animal))))                    ; transitive — no genl fact for this
    (testing "subtype query"
      (let [xs (set (map #(get % '?x) (v/ask kb (list 'genl '?x animal) 'CxUniverse)))]
        (is (contains? xs dog))
        (is (contains? xs mammal))))
    (testing "ground genl decided by the closure"
      (is (v/ask? kb (list 'genl dog animal) 'CxUniverse))
      (is (not (v/ask? kb (list 'genl animal dog) 'CxUniverse))))))

(tu/deftest-kb the-genlmonad-prover-answers-from-the-genlcx-closure-between-monads
  (tu/with-terms [CxLow CxMid CxTop]
    (v/assert kb (list 'genlCx CxLow CxMid) 'CxUniverse)
    (v/assert kb (list 'genlCx CxMid CxTop) 'CxUniverse)
    (testing "ground goals, through two edges and not the reverse"
      (is (true? (v/ask? kb (list 'genlMonad CxLow CxTop) 'CxUniverse)))
      (is (not (v/ask? kb (list 'genlMonad CxTop CxLow) 'CxUniverse))))
    (testing "a CxTimeFn application written in place is read as its monad"
      (is (true? (v/ask? kb (list 'genlMonad (list 'CxTimeFn CxLow '(YearFn 2000)) CxTop) 'CxUniverse))))
    (testing "an open side binds each monad the closure reaches"
      (is (= #{CxLow CxMid CxTop}
             (set (map #(get % '?x) (v/ask kb (list 'genlMonad '?x CxTop) 'CxUniverse))))))))

(tu/deftest-kb the-self-pair-goal-answers-the-reflexive-closure
  ;; `genls` / `context-up` are reflexive closures, so a self-pair holds of every node
  ;; the relation holds at all — the arm exists to bind one variable rather than throw
  ;; on a duplicate map key, and its answer is the node set, not the empty set.
  (tu/with-terms [dog_t animal_t CxA]
    (v/assert kb (list 'genl dog_t animal_t) 'CxUniverse)
    (v/assert kb (list 'genlCx CxA 'CxUniverse) 'CxUniverse)
    (testing "ground self-pairs are decided by the reflexive closure"
      (is (v/ask? kb (list 'genl dog_t dog_t) 'CxUniverse))
      (is (v/ask? kb (list 'genlCx CxA CxA) 'CxUniverse)))
    (testing "the open self-pair binds every node of the relation, without throwing"
      (let [xs (set (map #(get % '?x) (v/ask kb (list 'genl '?x '?x) 'CxUniverse)))]
        (is (contains? xs dog_t))
        (is (contains? xs animal_t)))
      (let [cs (set (map #(get % '?x)
                         (v/ask kb (list 'genlCx '?x '?x) 'CxUniverse)))]
        (is (contains? cs CxA))))))

(tu/deftest-kb disjointness-prover-answers-disjoint
  (let [dog (tu/tmp-type) cat (tu/tmp-type) fish (tu/tmp-type)]
    (v/assert kb (list 'disjoint dog cat) 'CxUniverse)
    (testing "ground disjointness"
      (is (v/ask? kb (list 'disjoint dog cat) 'CxUniverse))
      (is (not (v/ask? kb (list 'disjoint dog fish) 'CxUniverse))))
    (testing "enumerate what a type is disjoint with"
      (is (= #{cat} (set (map #(get % '?t) (v/ask kb (list 'disjoint dog '?t) 'CxUniverse))))))))

(tu/deftest-kb ask-reaches-a-forward-derived-fact-but-expands-no-rule
  ;; The two halves of what `ask` means for rules, and they are easy to conflate.  A
  ;; *forward* rule's conclusion is stored when the fixpoint runs it, so `ask` sees a
  ;; stored fact and needs no rule expansion to answer.  A *backward* rule's conclusion
  ;; is never stored, and `ask` expands no rule, so nothing in the registry reaches it —
  ;; that is `query` with a depth, or `prove`.
  (let [parentOf (tu/tmp-pred) grandparentOf (tu/tmp-pred) ancestorOf (tu/tmp-pred)
        tom (tu/tmp-ind) bob (tu/tmp-ind) ann (tu/tmp-ind)]
    (v/assert-rule kb [(list parentOf '?x '?y) (list parentOf '?y '?z)]
                   (list grandparentOf '?x '?z) 'CxFam {:direction :forward})
    (v/assert-rule kb [(list parentOf '?x '?y)] (list ancestorOf '?x '?y) 'CxFam
                   {:direction :backward})
    (v/assert kb (list parentOf tom bob) 'CxFam)
    (v/assert kb (list parentOf bob ann) 'CxFam)
    (testing "the forward rule's conclusion is stored, so the fact prover answers it"
      (is (= #{ann} (set (map #(get % '?who)
                              (v/ask kb (list grandparentOf tom '?who) 'CxFam)))))
      (is (seq (v/sentexes-matching kb (list grandparentOf tom ann) 'CxFam))
          "stored, which is why `ask` sees it"))
    (testing "the backward rule's conclusion is not, and `ask` does not expand it"
      (is (not (v/ask? kb (list ancestorOf tom '?who) 'CxFam)))
      (is (= #{bob} (set (map #(get % '?who)
                              (v/query kb (list ancestorOf tom '?who) 'CxFam
                                       {:max-depth 1}))))
          "the same conclusion, from the reader whose job is expanding rules"))))

(tu/deftest-kb no-member-of-the-registry-opens-a-proof-search
  ;; The invariant the whole closed-world half of the engine rests on.  `exceptWhen`,
  ;; `unknown`, `thereExists` and the aggregates all evaluate their argument through the
  ;; registry, and they are reached from inside a relabel loop — so a registry member
  ;; that backchained would put an unbounded proof search there.  `ask`'s cost being a
  ;; property of the goal rather than of the rule graph is the same fact.
  ;;
  ;; Stated as the `:search` tier being unoccupied, which is what `cost-tiers` says and
  ;; what makes `:max-cost :compute` and `:max-cost :search` select the same provers.
  (let [p (tu/tmp-pred) a (tu/tmp-ind) b (tu/tmp-ind)
        goal (list p a '?y)]
    (v/assert kb (list p a b) 'CxFam)
    (testing "no shipped prover claims the search tier"
      (is (= #{:lookup :compute}
             (set (map #(prover-types/cost % kb goal 'CxFam) (provers/registry kb))))
          "a :search member would be backward chaining inside every closed-world read"))
    (testing "so the two upper ceilings cannot narrow the registry differently"
      (is (= (provers/cost-capped-provers kb goal 'CxFam :compute)
             (provers/cost-capped-provers kb goal 'CxFam :search)
             (provers/registry kb))))
    (testing "while :lookup does narrow it"
      (is (< (count (provers/cost-capped-provers kb goal 'CxFam :lookup))
             (count (provers/registry kb)))))))

(tu/deftest-kb provers-describes-the-registry-in-order
  (let [ps (v/provers kb)
        rs (provers/registry kb)]
    (is (= (count rs) (count ps)))
    (is (= (mapv #(or (not-empty (.getSimpleName (class %))) (.getName (class %))) rs)
           (mapv :name ps)))
    (is (every? :default? ps) "a KB that registered none holds the built-ins alone")
    (let [t (first (filter #(= "TransitivityProver" (:name %)) ps))]
      (is (= #{'genl 'genlCx} (:answers t)))
      (is (= :lookup (:cost t)))
      (is (= 100 (:completeness t)))))
  (v/add-evaluatable kb 'evenSum (fn [a b] (even? (+ a b))))
  (let [added (last (v/provers kb))]
    (is (= 'evenSum (:pred added)))
    (is (= #{'evenSum} (:answers added)))
    (is (= #{2} (:arities added)))
    (is (nil? (:result added)))
    (is (= :lookup (:cost added)))
    (is (= 100 (:completeness added)))
    (is (not (:default? added))))
  (v/add-evaluatable kb 'sumOf (fn [a b] (+ a b)) {:result :first})
  (let [added (last (v/provers kb))]
    (is (= 'sumOf (:pred added)))
    (is (= #{2} (:arities added)))
    (is (= :first (:result added)))))

(tu/deftest-kb rule-planning-costs-antecedents-by-the-registry-and-memoizes-it
  ;; A chainer whose **leaf is the registry** must cost its antecedents by the registry:
  ;; a conjunct a cached closure answers costs the closure, not the handful of stored
  ;; edges the trie can count.  Level 7 is that chainer, so it is what this drives, and
  ;; `provers/registry-est-override` is the extension point under it.
  ;;
  ;; It counts registry consultations, which the cost ranking is what makes, so the
  ;; ranking is forced on whatever the run installed rather than the test standing aside
  ;; under `VAELII_PLAN=0`, which deletes the question.  This test only: the rest of the
  ;; file answers the same under the sweep.
  (tu/with-shipped [#'plan/*enabled*]
    (let [p1 (tu/tmp-pred) p2 (tu/tmp-pred) p3 (tu/tmp-pred) p4 (tu/tmp-pred) q (tu/tmp-pred)
          a (tu/tmp-ind) b (tu/tmp-ind) c (tu/tmp-ind) d (tu/tmp-ind) e (tu/tmp-ind)]
      ;; backward, so the conclusion is not stored and a chainer has to expand the rule —
      ;; four reorderable antecedents, none recursive, so the planner has a real choice
      (v/assert-rule kb [(list p1 '?a '?b) (list p2 '?b '?c) (list p3 '?c '?d) (list p4 '?d '?e)]
                     (list q '?a '?e) 'CxFam {:direction :backward})
      (v/assert kb (list p1 a b) 'CxFam)
      (v/assert kb (list p2 b c) 'CxFam)
      (v/assert kb (list p3 c d) 'CxFam)
      (v/assert kb (list p4 d e) 'CxFam)
      (let [goal  (list q a '?e)
            count-est (fn [f]
                        (let [calls (atom 0), orig provers/est-goal]
                          (with-redefs [provers/est-goal
                                        (fn [& args] (swap! calls inc) (apply orig args))]
                            (let [r (f)] [@calls r]))))
            [n7 answer] (count-est (fn [] (set (map (comp (fn [m] (get m '?e)) :bindings)
                                                    (v/lookup kb 7 goal 'CxFam)))))
            [np _]      (count-est #(v/prove kb goal 'CxFam))]
        (testing "the plan does not change the answer"
          (is (= #{e} answer)))
        (testing "the registry is consulted for the antecedents at all"
          (is (pos? n7) "nothing costed the antecedents by the registry"))
        (testing "est-goal is estimated once per distinct antecedent goal, not per pick"
          ;; With the memo the planner evaluates each goal once (<= 4); un-memoized it
          ;; re-estimates every remaining literal on every pick — 4 + 3 + 2 + 1 = 10 — so
          ;; this bound is the guard.
          (is (<= n7 4) (str "est-goal called " n7 " times for four antecedents")))
        (testing "and `prove`, whose leaf is the registry too, costs them the same way"
          (is (<= 1 np 4) (str "est-goal called " np " times for four antecedents")))))))

;; ---- different: the unique-name assumption ------------------------------

(defn- different-prover-applicable? [kb goal context]
  (prover-types/applicable? (provers/->DifferentProver) kb goal context))

(defn- plan-provers [kb goal context]
  (set (map :prover (v/query-plan kb goal context))))

(tu/deftest-kb different-holds-of-unmerged-symbols
  (tu/with-terms [Tom Bob Ann]
    (testing "two symbols nobody merged denote two things"
      (is (v/ask? kb (list 'different Tom Bob) 'CxUniverse))
      (is (v/ask? kb (list 'different Bob Ann) 'CxUniverse)))
    (testing "three arguments are pairwise distinct"
      (is (v/ask? kb (list 'different Tom Bob Ann) 'CxUniverse))
      (is (not (v/ask? kb (list 'different Tom Bob Tom) 'CxUniverse))
          "a repeat anywhere in the list breaks pairwise distinctness"))
    (testing "a term is never different from itself"
      (is (not (v/ask? kb (list 'different Tom Tom) 'CxUniverse))))
    (testing "the prover's plan entry claims completeness 100"
      (let [p (first (filter #(= "DifferentProver" (:prover %))
                             (v/query-plan kb (list 'different Tom Bob) 'CxUniverse)))]
        (is (some? p))
        (is (= 100 (:completeness p)))))))

(tu/deftest-kb different-with-a-free-argument-is-refused-not-answered
  ;; "no answers" and "refused" are different claims, and only the second is correct:
  ;; (different ?x Y) asks for every term in the KB outside Y's class.  So assert on
  ;; applicability, not on the (also empty) result set.
  (tu/with-terms [Tom Bob]
    (testing "ground goals are claimed"
      (is (different-prover-applicable? kb (list 'different Tom Bob) 'CxUniverse))
      (is (contains? (plan-provers kb (list 'different Tom Bob) 'CxUniverse)
                     "DifferentProver")))
    (testing "an unbound argument is refused outright"
      (doseq [goal [(list 'different '?x Bob)
                    (list 'different Tom '?y)
                    (list 'different '?x '?y)
                    (list 'different Tom Bob '?z)]]
        (is (not (different-prover-applicable? kb goal 'CxUniverse))
            (str "must be inapplicable: " goal))
        (is (not (contains? (plan-provers kb goal 'CxUniverse) "DifferentProver"))
            (str "must not appear in the plan: " goal))))
    (testing "a nested unbound argument is refused too"
      (is (not (different-prover-applicable?
                kb (list 'different (list 'fatherOf '?x) Bob) 'CxUniverse))))
    (testing "fewer than two arguments says nothing to be distinct about"
      (is (not (different-prover-applicable? kb (list 'different Tom) 'CxUniverse))))))

(tu/deftest-kb different-reads-the-equality-closure
  (tu/with-terms [Obama BarackObama Bush]
    (v/assert kb (list 'sameAs Obama BarackObama) 'CxUniverse)
    (is (tax/same-class? (reasoning/taxonomy kb) Obama BarackObama)
        "asserting `sameAs` merges — everything below reads the class it built")
    (testing "merged terms are not different"
      (is (not (v/ask? kb (list 'different Obama BarackObama) 'CxUniverse)))
      (is (v/ask? kb (list 'different Obama Bush) 'CxUniverse)
          "a third, unmerged term still is")
      (is (not (v/ask? kb (list 'different Obama BarackObama Bush) 'CxUniverse))
          "one merged pair breaks pairwise distinctness for the whole list"))))

;; Congruence, which is the half a flat class lookup cannot answer: the closure is keyed by
;; symbol, so a compound argument is never a key in it.  Normalizing the whole argument in
;; one lookup leaves `(F 5 Kilogram)` unchanged and reports it different from `(F 5 Kg)`
;; with the merge believed; `res/representative-term` descends instead, and these assert the
;; difference in both directions so neither can regress unnoticed.

(tu/deftest-kb different-descends-into-compound-arguments
  (tu/with-terms [Kilogram Kg Gram QuantityFn]
    (v/assert kb (list 'sameAs Kilogram Kg) 'CxUniverse)
    (let [q (fn [u] (list QuantityFn 5 u))]
      (is (not (v/ask? kb (list 'different (q Kilogram) (q Kg)) 'CxUniverse))
          "same functor, same number, merged units — one term under congruence")
      (is (v/ask? kb (list 'different (q Kilogram) (q Gram)) 'CxUniverse)
          "an unmerged unit still tells the two compounds apart")
      (is (v/ask? kb (list 'different (q Kilogram) (list QuantityFn 6 Kg)) 'CxUniverse)
          "merging the unit does not merge compounds differing elsewhere")
      (testing "and it descends past the first level"
        (is (not (v/ask? kb (list 'different (q (q Kilogram)) (q (q Kg))) 'CxUniverse))
            "the merged symbol sits two compounds deep and still normalizes")))))

(tu/deftest-kb query-plan-exposes-estimates
  (let [dog (tu/tmp-type) animal (tu/tmp-type) likes (tu/tmp-pred)]
    (v/assert kb (list 'genl dog animal) 'CxUniverse)
    (testing "a genl goal is served by a single complete prover (transitivity)"
      (let [plan (v/query-plan kb (list 'genl dog '?y) 'CxUniverse)
            trans (first (filter #(= "TransitivityProver" (:prover %)) plan))]
        (is (= 100 (:completeness trans)))
        (is (number? (:est-bindings trans)))
        (is (contains? (set provers/cost-tiers) (:cost trans)))))
    (testing "a plain predicate goal has no complete prover (facts + rules combine)"
      (let [plan (v/query-plan kb (list likes '?a '?b) 'CxUniverse)]
        (is (every? #(< (:completeness %) 100) plan))))))

(tu/deftest-kb custom-prover-is-pluggable
  ;; a trivial prover that always yields one empty solution for goals it likes
  (defrecord AlwaysProver []
    prover-types/Prover
    (applicable?  [_ _ goal _] (= 'magic (first goal)))
    (est-bindings [_ _ _ _] 1)
    (cost         [_ _ _ _] :lookup)
    (completeness [_ _ _ _] 100)
    (solve        [_ _ _ _] [{}]))
  (v/add-prover kb (->AlwaysProver))
  (is (v/ask? kb '(magic Anything) 'CxUniverse)))

(tu/deftest-kb a-prover-built-from-fns-answers-with-the-readings-it-was-given
  (tu/with-terms [nearTo]
    (let [goal? (fn [_ goal _] (and (seq? goal) (= nearTo (first goal))))]
      (v/add-prover kb (v/prover {:applicable?  goal?
                                  :solve        (fn [_ [_ a b] _] (if (= a b) [{}] []))
                                  :est-bindings (fn [_ goal _] (if (some symbol? (rest goal)) 64 1))
                                  :cost         :lookup
                                  :completeness 100}))
      (is (v/ask? kb (list nearTo 1 1) 'CxUniverse))
      (is (not (v/ask? kb (list nearTo 1 2) 'CxUniverse)))
      (is (= [{:est-bindings 1 :cost :lookup :completeness 100}]
             (map #(select-keys % [:est-bindings :cost :completeness])
                  (filter #(= "FnProver" (:prover %))
                          (v/query-plan kb (list nearTo 1 2) 'CxUniverse))))))
    (testing "the defaults: compute, partial, one answer for a ground goal"
      (let [pr (v/prover {:applicable? (constantly true) :solve (constantly [])})]
        (is (= [1 :compute 50]
               ((juxt prover-types/est-bindings prover-types/cost prover-types/completeness)
                pr kb (list nearTo 1 2) 'CxUniverse)))))))

(deftest prover-refuses-a-spec-it-cannot-read
  (let [f        (fn [_ _ _] [])
        mismatch #(try (v/prover %) nil
                       (catch clojure.lang.ExceptionInfo e
                         ((juxt :type :mismatch) (ex-data e))))]
    (doseq [[spec want] [[{:solve f}                                     :missing-value]
                         [{:applicable? f}                               :missing-value]
                         [{:applicable? f :solve f :solve-with-support f} :conflict]
                         [{:applicable? f :solve-with-support f}          :missing-companion]
                         [{:applicable? f :solve-with-support f :support-functors '#{p}}
                          :missing-companion]
                         [{:applicable? f :solve f :support-sources '#{p}} :missing-companion]
                         [{:applicable? f :solve f :slove f}              :unknown-key]
                         [{:applicable? :p :solve f}                      :bad-value]
                         [{:applicable? f :solve f :cost :cheap}          :bad-value]
                         [{:applicable? f :solve f :completeness 101}     :bad-value]
                         [{:applicable? f :solve f :est-bindings -1}      :bad-value]
                         [{:applicable? f :solve-with-support f :support-functors #{}
                           :support-sources #{}}                          :bad-value]
                         [{:applicable? f :solve-with-support f :support-functors '[p]
                           :support-sources #{}}                          :bad-value]]]
      (is (= [:unknown-option want] (mismatch spec)) (pr-str spec)))))

(tu/deftest-kb a-prover-built-from-fns-refuses-an-answer-it-cannot-read
  (tu/with-terms [nearTo farFrom]
    (let [on      (fn [p] (fn [_ goal _] (and (seq? goal) (= p (first goal)))))
          refused #(try (doall (v/ask kb (list % 1 2) 'CxUniverse)) nil
                        (catch clojure.lang.ExceptionInfo e (:option (ex-data e))))]
      (v/add-prover kb (v/prover {:applicable? (on nearTo) :support-functors #{nearTo}
                                  :support-sources #{}
                                  :solve-with-support (fn [_ _ _] [[{} [{:id 1}]]])}))
      (v/add-prover kb (v/prover {:applicable? (on farFrom) :solve (fn [_ _ _] [[]])}))
      (is (= :solve-with-support (refused nearTo)) "a sentex map where a handle belongs")
      (is (= :solve (refused farFrom)) "a vector where a binding map belongs"))))

;; ---- declared-transitive predicates --------------------------------------
;; `(transitive P)` is *metadata*, not a cached relation: nothing about P lives in the
;; taxonomy's adjacency, so there is no depth potential to maintain and no arrival
;; order to be sensitive to.  The whole cost is at query time, and a closed goal asks
;; about one pair rather than for the closure.

(tu/deftest-kb declared-transitive-closure-and-its-limits
  (let [larger (tu/tmp-pred "typeLargerThan")
        r      (fn [i] (tu/fresh-term :individual (str "R" i)))
        rs     (mapv r (range 6))]
    (v/assert kb (list 'transitive larger) 'CxUniverse)
    (doseq [i (range 1 6)]
      (v/assert kb (list larger (rs (dec i)) (rs i)) 'CxUniverse))
    (testing "a chain is answered end to end, and not backwards"
      (is (v/ask? kb (list larger (rs 0) (rs 5)) 'CxUniverse))
      (is (not (v/ask? kb (list larger (rs 5) (rs 0)) 'CxUniverse))))
    (testing "an open argument still enumerates the whole reach"
      (is (= (set (rest rs))
             (set (map #(get % '?y) (v/ask kb (list larger (rs 0) '?y) 'CxUniverse))))))
    (testing "nothing of it is stored in the taxonomy — only the declaration is"
      (is (v/has-prop? kb :transitive larger))
      (is (empty? (filter #(= larger %) (v/types kb)))))))

(tu/deftest-kb a-closed-transitive-goal-stops-at-its-answer
  ;; The membership question is not the closure question.  Building the closure to
  ;; answer it charges a near pair for the whole extent; `reaches?` stops at the
  ;; sighting, so a two-hop answer never visits the far end of the chain.
  (let [larger (tu/tmp-pred "typeLargerThan")
        r      (fn [i] (tu/fresh-term :individual (str "R" i)))
        n      60
        rs     (mapv r (range (inc n)))]
    (v/assert kb (list 'transitive larger) 'CxUniverse)
    (v/with-deferred-settle kb
      (doseq [i (range 1 (inc n))]
        (v/assert kb (list larger (rs (dec i)) (rs i)) 'CxUniverse {:chain? false})))
    ;; how far the walk goes is how many neighbour sets it had to build
    (let [answered (atom nil)
          near     (tu/neighbours-built
                    #(reset! answered (v/ask? kb (list larger (rs 0) (rs 2)) 'CxUniverse)))
          _        (is @answered)
          far      (tu/neighbours-built
                    #(reset! answered (v/ask? kb (list larger (rs 0) (rs n)) 'CxUniverse)))]
      (is @answered)
      (is (< near far)
          "a near answer must cost less than the far one — it did not stop early"))))

(tu/deftest-kb a-cyclic-transitive-predicate-terminates
  ;; `wff` refuses a `genl` / `genlCx` cycle; nothing refuses one here, because a
  ;; user-declared transitive relation means what the user said — and a cycle in a
  ;; transitive relation really does entail reflexivity around the loop.  What must
  ;; hold is that the walk terminates rather than spinning.
  (let [nx (tu/tmp-pred "nextTo")
        [a b c] [(tu/tmp-ind) (tu/tmp-ind) (tu/tmp-ind)]]
    (v/assert kb (list 'transitive nx) 'CxUniverse)
    (v/assert kb (list nx a b) 'CxUniverse)
    (v/assert kb (list nx b c) 'CxUniverse)
    (v/assert kb (list nx c a) 'CxUniverse)
    (is (v/ask? kb (list nx a c) 'CxUniverse))
    (is (v/ask? kb (list nx a a) 'CxUniverse) "reflexive around the loop, and it returns")
    (is (= #{a b c} (set (map #(get % '?y) (v/ask kb (list nx a '?y) 'CxUniverse)))))))

(tu/deftest-kb the-walk-reads-hops-through-the-subsumption-fan
  ;; Each hop of the walk is a `matches-visible` read, so a hop written on a
  ;; *sub-predicate* of the transitive one is on the graph: the closure composes with
  ;; the predicate hierarchy rather than reading one functor's postings.  The edge
  ;; arrives late and is retracted again, because the failures worth catching here are
  ;; a fan that reads every predicate and a closure cache that outlives the edge —
  ;; both invisible to a test that asserts everything first and asks once.
  (tu/with-terms [typeLargerThan muchLargerThan A B C]
    (v/with-deferred-settle kb
      (v/assert kb (list 'transitive typeLargerThan) 'CxUniverse)
      (v/assert kb (list muchLargerThan A B) 'CxUniverse)
      (v/assert kb (list typeLargerThan B C) 'CxUniverse))
    (is (not (v/ask? kb (list typeLargerThan A C) 'CxUniverse))
        "without the edge the sub-predicate's fact is not a hop, and the chain is broken")
    (v/assert kb (list 'genl muchLargerThan typeLargerThan) 'CxUniverse)
    (is (v/ask? kb (list typeLargerThan A C) 'CxUniverse)
        "the late edge puts the first hop on the graph")
    (is (not (v/ask? kb (list typeLargerThan C A) 'CxUniverse)) "and not backwards")
    (is (= #{B C} (set (map #(get % '?y)
                            (v/ask kb (list typeLargerThan A '?y) 'CxUniverse))))
        "the open goal enumerates through the fan too")
    (is (not (v/ask? kb (list muchLargerThan A C) 'CxUniverse))
        "transitivity stays with the predicate that declared it")
    (v/retract! kb (v/handle-of kb (list 'genl muchLargerThan typeLargerThan)
                                'CxUniverse))
    (is (not (v/ask? kb (list typeLargerThan A C) 'CxUniverse))
        "and retracting the edge breaks the chain again")))

(tu/deftest-kb a-partner-spelled-edge-of-a-sub-predicate-is-an-edge-of-the-super
  ;; (inverse P' Q) with (genl P' P): a stored (Q y x) is (P' x y), and a P' tuple is a
  ;; P tuple by subsumption, however it is spelled — so the partner spelling answers the
  ;; super-predicate's one-hop goal and is a hop of its walk, like every other spelling
  ;; of the same edge.
  (tu/with-terms [before strictlyBefore laterThan A B C]
    (v/with-deferred-settle kb
      (v/assert kb (list 'transitive before) 'CxUniverse)
      (v/assert kb (list 'genl strictlyBefore before) 'CxUniverse)
      (v/assert kb (list 'inverse strictlyBefore laterThan) 'CxUniverse)
      (v/assert kb (list before A B) 'CxUniverse)
      (v/assert kb (list laterThan C B) 'CxUniverse))
    (is (v/ask? kb (list strictlyBefore B C) 'CxUniverse)
        "the sub-predicate reads its own partner")
    (is (v/ask? kb (list before B C) 'CxUniverse)
        "and so does the super-predicate: the same tuple under the wider name")
    (is (v/ask? kb (list before A C) 'CxUniverse)
        "so the chain crosses the partner-spelled hop")
    (is (not (v/ask? kb (list before C A) 'CxUniverse)) "and not backwards")
    (is (= #{B C} (set (map #(get % '?y)
                            (v/ask kb (list before A '?y) 'CxUniverse))))
        "the open walk enumerates across it")))

(tu/deftest-kb a-sub-predicates-partner-composes-only-where-it-is-declared
  ;; The composed read rests on the inverse declaration like the fan rests on the genl
  ;; edge: a partner declared where the asker cannot see it contributes no spelling.
  (tu/with-terms [before2 strictlyBefore2 laterThan2 A B C CxA CxB]
    (v/with-deferred-settle kb
      (v/assert kb (list 'genlCx CxA 'CxUniverse) 'CxUniverse)
      (v/assert kb (list 'genlCx CxB 'CxUniverse) 'CxUniverse)
      (v/assert kb (list 'transitive before2) 'CxUniverse)
      (v/assert kb (list 'genl strictlyBefore2 before2) 'CxUniverse)
      (v/assert kb (list 'inverse strictlyBefore2 laterThan2) CxA)
      (v/assert kb (list before2 A B) 'CxUniverse)
      (v/assert kb (list laterThan2 C B) 'CxUniverse))
    (is (v/ask? kb (list before2 A C) CxA)
        "the declaring context composes the chain")
    (is (not (v/ask? kb (list before2 A C) CxB))
        "a sibling that cannot see the declaration gets no partner spelling")))

(tu/deftest-kb the-transitive-licence-is-read-from-the-asking-context-by-the-prover
  ;; `applicable?` reads `(transitive p)` from the vantage — the prover's own half of
  ;; the licence scoping `inherit_test` asserts for preservation.  A fresh KB, because
  ;; CxUniverse decontextualizes `transitive` and would lift the declaration where
  ;; every context sees it.
  (tu/with-terms [reaches X Y Z CxA CxB]
    (v/with-deferred-settle kb
      (v/assert kb (list 'genlCx CxA 'CxUniverse) 'CxUniverse)
      (v/assert kb (list 'genlCx CxB 'CxUniverse) 'CxUniverse)
      (v/assert kb (list 'transitive reaches) CxA)
      (v/assert kb (list reaches X Y) 'CxUniverse)
      (v/assert kb (list reaches Y Z) 'CxUniverse))
    (is (v/ask? kb (list reaches X Z) CxA) "the declaring context composes the chain")
    (is (not (v/ask? kb (list reaches X Z) CxB))
        "a sibling holding both hops and no licence closes nothing")
    (is (not (v/ask? kb (list reaches X Z) 'CxUniverse))
        "and neither does the root, which cannot see down to the licence")))

(tu/deftest-kb a-partner-hop-is-read-from-the-asking-context
  ;; The other scoping channel of the partner probe: the declaration was visible
  ;; everywhere, and the partner *fact* is not.
  (tu/with-terms [before after A B C CxA CxB]
    (v/with-deferred-settle kb
      (v/assert kb (list 'genlCx CxA 'CxUniverse) 'CxUniverse)
      (v/assert kb (list 'genlCx CxB 'CxUniverse) 'CxUniverse)
      (v/assert kb (list 'transitive before) 'CxUniverse)
      (v/assert kb (list 'inverse before after) 'CxUniverse)
      (v/assert kb (list before A B) 'CxUniverse)
      (v/assert kb (list after C B) CxA))
    (is (v/ask? kb (list before A C) CxA) "A sees the partner-spelled hop")
    (is (not (v/ask? kb (list before A C) CxB))
        "the hop lives where B cannot see it")
    (is (not (v/ask? kb (list before A C) 'CxUniverse)))))

(tu/deftest-kb the-partner-probe-fans-over-the-partners-sub-predicates
  ;; The partner probe goes through `matches-visible`, so a hop stored under a
  ;; *sub-predicate of the partner* is the same edge again: `(immediatelyAfter C B)`
  ;; is an `after` fact by subsumption, and an `after` fact is a `before` edge.
  (tu/with-terms [before after immediatelyAfter A B C]
    (v/with-deferred-settle kb
      (v/assert kb (list 'transitive before) 'CxUniverse)
      (v/assert kb (list 'inverse before after) 'CxUniverse)
      (v/assert kb (list 'genl immediatelyAfter after) 'CxUniverse)
      (v/assert kb (list before A B) 'CxUniverse)
      (v/assert kb (list immediatelyAfter C B) 'CxUniverse))
    (is (v/ask? kb (list before A C) 'CxUniverse))
    (is (not (v/ask? kb (list before C A) 'CxUniverse)) "and not backwards")
    (is (= #{B C} (set (map #(get % '?y)
                            (v/ask kb (list before A '?y) 'CxUniverse)))))))

(tu/deftest-kb a-cycle-closed-on-the-partner-spelling-is-found
  ;; The `(P ?x ?x)` arm seeds and steps through the partner probes too, so a cycle
  ;; whose return edge is spelled on the partner — or on the mirror — is a cycle.
  (testing "the return edge on the declared partner"
    (tu/with-terms [follows precedes N0 N1]
      (v/with-deferred-settle kb
        (v/assert kb (list 'transitive follows) 'CxUniverse)
        (v/assert kb (list 'inverse follows precedes) 'CxUniverse)
        (v/assert kb (list follows N0 N1) 'CxUniverse)
        (v/assert kb (list precedes N0 N1) 'CxUniverse))
      (is (= #{N0 N1}
             (set (map #(get % '?x) (v/ask kb (list follows '?x '?x) 'CxUniverse)))))))
  (testing "every edge of a symmetric transitive predicate is on a two-cycle"
    (tu/with-terms [linkedTo M0 M1]
      (v/with-deferred-settle kb
        (v/assert kb (list 'transitive linkedTo) 'CxUniverse)
        (v/assert kb (list 'symmetric linkedTo) 'CxUniverse)
        (v/assert kb (list linkedTo M0 M1) 'CxUniverse))
      (is (= #{M0 M1}
             (set (map #(get % '?x) (v/ask kb (list linkedTo '?x '?x) 'CxUniverse)))))))
  (testing "a cycle only one context can close answers only there"
    (tu/with-terms [routesTo K0 K1 CxA CxB]
      (v/with-deferred-settle kb
        (v/assert kb (list 'genlCx CxA 'CxUniverse) 'CxUniverse)
        (v/assert kb (list 'genlCx CxB 'CxUniverse) 'CxUniverse)
        (v/assert kb (list 'transitive routesTo) 'CxUniverse)
        (v/assert kb (list routesTo K0 K1) 'CxUniverse)
        (v/assert kb (list routesTo K1 K0) CxA))
      (is (= #{K0 K1}
             (set (map #(get % '?x) (v/ask kb (list routesTo '?x '?x) CxA)))))
      (is (empty? (v/ask kb (list routesTo '?x '?x) CxB))))))

(tu/deftest-kb a-symmetric-goal-reads-its-mirror-spelling-only-under-a-sub-predicate-that-is-not-symmetric
  ;; The fact read of `(nearTo Xa Xb)` probes both orders of each fanned predicate whose
  ;; own mark the reader believes.  A sub-predicate with no mark, or one whose mark an
  ;; `except` hides from the reader, is read in the written order alone, so its stored
  ;; `(touches Xb Xa)` answers only through the mirror's fact read.
  (doseq [sub-mark [:believed :absent :excepted-at-reader]]
    (tu/with-terms [nearTo touches Xa Xb CxB]
      (v/assert kb (list 'genlCx CxB 'CxUniverse) 'CxUniverse)
      (v/assert kb (list 'symmetric nearTo) 'CxUniverse)
      (when (not= sub-mark :absent)
        (let [h (v/assert kb (list 'symmetric touches) 'CxUniverse)]
          (when (= sub-mark :excepted-at-reader)
            (v/assert kb (list 'except (sx/sentex-handle h)) CxB))))
      (v/assert kb (list 'genl touches nearTo) 'CxUniverse)
      (v/assert kb (list touches Xb Xa) 'CxUniverse)
      (let [read   (atom [])
            mv     res/matches-visible
            goal   (list nearTo Xa Xb)
            answer (with-redefs [res/matches-visible
                                 ;; the 3-arity calls the var's 4-arity, which counts
                                 (fn ([k s c] (mv k s c))
                                   ([k s c x] (swap! read conj s) (mv k s c x)))]
                     (doall (provers/solve-goal kb goal CxB)))]
        (is (= [{}] answer) (str sub-mark))
        (is (= {goal 1 (list nearTo Xb Xa) (if (= sub-mark :believed) 0 1)}
               (merge {goal 0 (list nearTo Xb Xa) 0}
                      (frequencies (filter #(= nearTo (first %)) @read))))
            (str sub-mark))
        (is (= #{Xb} (set (map #(get % '?x) (v/ask kb (list nearTo Xa '?x) CxB))))
            (str sub-mark))))))

(tu/deftest-kb the-open-extent-includes-partner-spelled-pairs
  ;; A wholly-open transitive goal answers from the extent, and the extent speaks both
  ;; spellings: a pair recorded only on the partner is in it, and the derived
  ;; transitive pair is not — the walk contributes nothing with both ends open.
  (tu/with-terms [before after A B C]
    (v/with-deferred-settle kb
      (v/assert kb (list 'transitive before) 'CxUniverse)
      (v/assert kb (list 'inverse before after) 'CxUniverse)
      (v/assert kb (list before A B) 'CxUniverse)
      (v/assert kb (list after C B) 'CxUniverse))
    (is (= #{[A B] [B C]}
           (set (map (juxt #(get % '?x) #(get % '?y))
                     (v/ask kb (list before '?x '?y) 'CxUniverse))))
        "the stored extent in both spellings, and no derived pair")))

(tu/deftest-kb a-defeated-edge-is-not-answered-from-the-held-set-by-a-closed-goal
  ;; The closed arm consults the closure cache an open ask filled; a mid-chain defeat
  ;; retires the entry through the change clock, and the fallthrough walk refuses the
  ;; disbelieved hop.  The one sequence where a clock bug answers a ground pair from a
  ;; dead closure.
  (tu/with-terms [feeds A B C]
    (v/with-deferred-settle kb
      (v/assert kb (list 'transitive feeds) 'CxUniverse)
      (v/assert kb (list feeds A B) 'CxUniverse)
      (v/assert kb (list feeds B C) 'CxUniverse))
    (is (= #{B C} (set (map #(get % '?y) (v/ask kb (list feeds A '?y) 'CxUniverse))))
        "the open ask holds the closure")
    (v/assert kb (list 'not (list feeds B C)) 'CxUniverse {:strength :monotonic})
    (is (not (v/ask? kb (list feeds A C) 'CxUniverse))
        "the defeated hop is not answered from the held set")
    (is (= #{B} (set (map #(get % '?y) (v/ask kb (list feeds A '?y) 'CxUniverse)))))
    (v/retract! kb (v/handle-of kb (list 'not (list feeds B C)) 'CxUniverse))
    (is (v/ask? kb (list feeds A C) 'CxUniverse)
        "and the revived hop closes the chain again")))

(tu/deftest-kb the-walk-travels-only-hops-the-asker-can-see
  ;; And each hop is read *from the asking context*: a middle hop stored where the
  ;; asker cannot see it is a break in the chain, not an edge of it.  The licence has
  ;; the same scoping (`inherit_test`); this asserts the hops themselves.
  (tu/with-terms [reachesTo A B C CxA CxB]
    (v/with-deferred-settle kb
      (v/assert kb (list 'genlCx CxA 'CxUniverse) 'CxUniverse)
      (v/assert kb (list 'genlCx CxB 'CxUniverse) 'CxUniverse)
      (v/assert kb (list 'transitive reachesTo) 'CxUniverse)
      (v/assert kb (list reachesTo A B) 'CxUniverse)
      (v/assert kb (list reachesTo B C) CxA))
    (is (v/ask? kb (list reachesTo A C) CxA) "A sees both hops")
    (is (not (v/ask? kb (list reachesTo A C) CxB))
        "the middle hop lives where B cannot see it")
    (is (not (v/ask? kb (list reachesTo A C) 'CxUniverse))
        "visibility reads upward only, so the root does not see A's hop either")
    (is (v/ask? kb (list reachesTo A B) CxB) "the visible half still answers")))

(tu/deftest-kb an-inferred-argument-type-is-read-from-the-asking-context
  ;; `ArgTypeProver` types a term from how it is *used*, and a usage is a stored fact
  ;; with a context: a reader that cannot see `(eats Muffet Bone1)` must not learn from
  ;; it that Bone1 is food.  The declaration half was already scoped
  ;; (`res/constraining-predicates`, through `matches-visible`); this asserts the tuple
  ;; half beside it.
  (tu/with-terms [eats food_t Muffet Bone1 CxA CxB]
    (v/with-deferred-settle kb
      (v/assert kb (list 'genlCx CxA 'CxUniverse) 'CxUniverse)
      (v/assert kb (list 'genlCx CxB 'CxUniverse) 'CxUniverse)
      (v/assert kb (list 'genl food_t 'thing) 'CxUniverse {:strength :monotonic})
      (v/assert kb (list 'arg eats 2 food_t) 'CxUniverse {:strength :monotonic})
      (v/assert kb (list eats Muffet Bone1) CxA {:strength :monotonic}))
    (is (not (v/ask? kb (list eats Muffet Bone1) CxB))
        "the usage itself is invisible from the sibling")
    (is (v/ask? kb (list food_t Bone1) CxA)
        "the context that sees the usage infers the type from it")
    (is (not (v/ask? kb (list food_t Bone1) CxB))
        "and the one that cannot see the usage infers nothing from it")
    (is (v/ask? kb (list food_t Bone1) '?ctx)
        "the any-context read is unscoped, as every other scoped read here is")))

;; ---- an open argument-typed membership -----------------------------------

(def ^:private argument-typed-conjunctions
  "`[label facts goals want]` per row, each a fn of the row's temporaries.  Every fact is
  stated in `CxA`; `want` is the conjunction's answer set under either reading."
  [["a declaration types the join variable"
    (fn [{:syms [p1 t1 X Y]}]
      [[(list 'arg p1 1 t1) (list p1 X Y)]
       [(list p1 '?a '?b) (list t1 '?a)]
       #{{'?a X '?b Y}}])]
   ["three conjuncts, one member stored under a spec through genl"
    (fn [{:syms [p1 p2 t0 t1 X Y Z Q]}]
      [[(list 'arg p1 1 t1) (list 'genl t0 t1) (list t0 Z) (list p1 X Y) (list p1 Z Y)
        (list p2 Y Q)]
       [(list t1 '?a) (list p1 '?a '?b) (list p2 '?b '?c)]
       #{{'?a X '?b Y '?c Q} {'?a Z '?b Y '?c Q}}])]
   ["two declared types and no other binder"
    (fn [{:syms [p1 p3 t1 t2 X Y Q R]}]
      [[(list 'arg p1 1 t1) (list 'arg p3 1 t2) (list p1 X Y) (list p3 Q R) (list t2 X)]
       [(list t1 '?a) (list t2 '?a)]
       #{{'?a X}}])]
   ["a thing-typed position, which mints nothing"
    (fn [{:syms [p4 W V]}]
      [[(list 'arg p4 1 'thing) (list p4 W V)]
       [(list p4 '?a '?b) (list 'thing '?a)]
       #{{'?a W '?b V}}])]
   ["a declared type an arity statement binds to two"
    (fn [{:syms [p6 t6 M N]}]
      [[(list 'arg p6 1 t6) (list 'arity t6 2) (list p6 M N)]
       [(list p6 '?a '?b) (list t6 '?a)]
       #{{'?a M '?b N}}])]
   ["no member of the type fills the other conjunct"
    (fn [{:syms [p1 p2 t1 X Y Q R]}]
      [[(list 'arg p1 1 t1) (list p1 X Y) (list p2 Q R)]
       [(list t1 '?a) (list p2 '?a '?b)]
       #{}])]])

(tu/deftest-kb an-argument-typed-conjunction-answers-alike-in-every-conjunct-order
  ;; each reading asserts its own copy, since the entailing one mints at the write
  (doseq [[reading entailing?] [["constraint-only" false] ["entailing" true]]
          [label row] argument-typed-conjunctions]
    (binding [argument/*assertive-arg-types?* entailing?]
      (tu/with-terms [CxA p1 p2 p3 p4 p6 t0 t1 t2 t6 X Y Z Q R W V M N]
        (let [[facts goals want] (row {'p1 p1 'p2 p2 'p3 p3 'p4 p4 'p6 p6 't0 t0 't1 t1
                                       't2 t2 't6 t6 'X X 'Y Y 'Z Z 'Q Q 'R R 'W W 'V V
                                       'M M 'N N})]
          (v/assert kb (list 'genlCx CxA 'CxUniverse) 'CxUniverse)
          (doseq [f facts] (v/assert kb f CxA))
          (doseq [planned? [true false]
                  order    (tu/permutations goals)]
            (is (= want (set (binding [plan/*enabled* planned?] (v/query kb (vec order) CxA))))
                (str reading ", " label ", planned " planned? ", " (vec order)))))))))

(tu/deftest-kb a-joined-conjunct-binding-an-output-runs-once-its-inputs-are-bound
  (doseq [row [:evaluatable :argn]]
    (tu/with-terms [chk mSum numOf said likes person calm Ann Bob Carl]
      (let [[fact gen writes reads]
            (case row
              :evaluatable [(list numOf Ann 0) #(list numOf % '?n) (list mSum '?m '?n 1) (list chk '?m)]
              :argn        [(list said Ann (list likes (list likes Bob Carl) Carl)) #(list said % '?n)
                            (list 'argN '?m 1 '?n) (list 'argN Bob 1 '?m)])]
        (case row
          :evaluatable (do (v/add-evaluatable kb mSum + {:result :first})
                           (v/add-evaluatable kb chk #(= 1 %)))
          :argn        (v/assert kb (list 'quotedArg said 2 'formula) 'CxUniverse))
        (v/assert kb (list 'implies (list 'and (list person '?p)
                                          (list 'unknown (list 'thereExists '[?n ?m]
                                                               (list 'and reads writes (gen '?p)))))
                           (list calm '?p))
                  'CxUniverse {:direction :forward})
        (doseq [f [fact (list person Ann) (list person Bob)]] (v/assert kb f 'CxUniverse))
        (doseq [order (tu/permutations [reads writes (gen Ann)])]
          (is (v/ask? kb (list 'thereExists '[?n ?m] (cons 'and order)) 'CxUniverse)
              (str (name row) ", " (vec order))))
        (is (= [false true] (mapv #(v/ask? kb (list calm %) 'CxUniverse) [Ann Bob]))
            (str (name row) ": the forward rule's unknown, stored with `reads` first"))))))

(tu/deftest-kb stored-memberships-and-the-open-arm-answer-what-the-ground-arm-accepts
  ;; The entailing reading believes a minted membership in a type `arity/mintable-type?`
  ;; admits, so `ArgTypeProver` answers an open goal only for the others; together they
  ;; answer the individuals the ground arm types.  `t5` is declared in CxA and used in CxB, so only
  ;; CxC, which sees both, types `M`.
  (tu/with-entailing
    (tu/with-terms [CxA CxB CxC p1 p4 p5 p6 t1 t5 t6 X Y W V M N K L]
      (v/assert kb (list 'genlCx CxA 'CxUniverse) 'CxUniverse)
      (v/assert kb (list 'genlCx CxB 'CxUniverse) 'CxUniverse)
      (v/assert kb (list 'genlCx CxC CxA) 'CxUniverse)
      (v/assert kb (list 'genlCx CxC CxB) 'CxUniverse)
      (doseq [f [(list 'arg p1 1 t1) (list p1 X Y)
                 (list 'arg p4 1 'thing) (list p4 W V)
                 (list 'arg p6 1 t6) (list 'arity t6 2) (list p6 K L)
                 (list 'arg p5 1 t5)]]
        (v/assert kb f CxA))
      (v/assert kb (list p5 M N) CxB)
      (let [individuals [X Y W V M N K L]
            answers     (fn [pv t ctx]
                          (set (keep #(get % '?a) (provers/solve-goal-with kb [pv] (list t '?a) ctx))))]
        (doseq [t [t1 'thing t6 t5] ctx [CxA CxB CxC]]
          (is (= (set (filter #(seq (prover-types/solve (provers/->ArgTypeProver) kb (list t %) ctx))
                              individuals))
                 (into (answers (provers/->FactProver) t ctx)
                       (answers (provers/->ArgTypeProver) t ctx)))
              (str t " at " ctx)))))))

(deftest the-shipped-prover-census-matches-the-docs
  (is (= 41 (count provers/default-provers))
      "docs/inference.md (\"Forty-one in all\") and docs/anytime.md's tier counts state this number"))
