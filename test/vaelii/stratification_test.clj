;; SPDX-License-Identifier: SSPL-1.0
;; Copyright © 2026 Vaelii LLC and the Vaelii contributors.
(ns vaelii.stratification-test
  "Stratification: a rule set with a **cycle through negation** is refused at assert
  time, as a well-formedness check over the rule dependency graph beside the `genl`
  cycle check.  See the Stratification section of
  [docs/exceptions.md](../../docs/exceptions.md).

  `exceptWhen` is negation as failure, so if one rule's exception depends on what
  another rule concludes and vice versa, the program admits zero or several stable
  models and which one you land in depends on arrival order — exactly what
  `docs/nmtms.md` forbids.  The two things this namespace has to assert are therefore
  symmetrical: every cycle crossing a negative edge is caught (including one that
  only closes through a genl subtype), and **no purely positive cycle is** —
  ordinary recursion is a supported feature, not a violation.

  House rules as everywhere: gensym'd temporaries via `tu/with-terms`, engine
  vocabulary (`genl`, `set/defaultRule`, `exceptWhen`) literal, and the neutral
  fixture asserts the KB is restored."
  (:require [clojure.string :as str]
            [clojure.test :refer [is testing use-fixtures]]
            [vaelii.core :as v]
            [vaelii.impl.checks :as checks]
            [vaelii.impl.protocols :as p]
            [vaelii.impl.provers :as provers]
            [vaelii.impl.rules :as vr]
            [vaelii.impl.taxonomy :as tax]
            [vaelii.impl.types.reasoning :as reasoning]
            [vaelii.impl.wff :as wff]
            [vaelii.test-util :as tu]))

(use-fixtures :each (tu/neutral-fresh tu/fresh))

(defn- except-rule
  "The shape docs/exceptions.md writes: an exception query wrapping a defeasible rule."
  [exception antes conseq]
  (list 'exceptWhen exception (list 'set/defaultRule (vr/rule-sentence antes conseq))))

(defn- cycle-text [data] (str/join " " (:cycle data)))

;; ---- cycles through negation are refused ---------------------------------

(tu/deftest-kb a-two-rule-cycle-through-negation-is-refused
  ;; R1 excepts on what R2 concludes; R2 excepts on what R1 concludes.  Neither rule
  ;; is objectionable alone — it is the second one that closes the cycle, and the
  ;; second one is what has to be refused.
  (tu/with-terms [base p q CxCyc]
    (is (v/assert kb (except-rule (list q '?x) [(list base '?x)] (list p '?x)) CxCyc)
        "the first rule is fine: nothing concludes its exception's predicate yet")
    (let [data (tu/assert-refusal-data kb (except-rule (list p '?x) [(list base '?x)] (list q '?x))
                                       CxCyc)]
      (testing "the rule closing the cycle is refused, and says so"
        (is (= :not-stratified (:type data))))
      (testing "the refusal names the cycle"
        (is (seq (:cycle data)))
        (is (str/includes? (cycle-text data) (str p)))
        (is (str/includes? (cycle-text data) (str q)))))))

(tu/deftest-kb a-three-rule-cycle-through-negation-is-refused
  ;; One negative edge is enough, however long the positive stretch that closes it:
  ;;   R1 excepts-on r -> R3 concludes r, depends on q -> R2 concludes q, depends on
  ;;   p -> R1 concludes p.
  (tu/with-terms [base p q r CxCyc]
    (is (v/assert kb (except-rule (list r '?x) [(list base '?x)] (list p '?x)) CxCyc))
    (is (v/assert kb (vr/rule-sentence [(list p '?x)] (list q '?x)) CxCyc {:direction :forward}))
    (let [data (tu/assert-refusal-data kb (vr/rule-sentence [(list q '?x)] (list r '?x)) CxCyc)]
      (testing "the third rule closes a cycle with one negative edge in it"
        (is (= :not-stratified (:type data)))))))

(tu/deftest-kb an-exception-that-mentions-the-rules-own-conclusion-is-refused
  ;; The degenerate case: a rule whose exception mentions the predicate it concludes
  ;; is a one-rule cycle.  It is refused on its *first* assert, which is only
  ;; possible because the graph counts the rule being added — it is not stored yet.
  (tu/with-terms [base p CxSelf]
    (let [data (tu/assert-refusal-data kb (except-rule (list p '?x) [(list base '?x)] (list p '?x))
                                       CxSelf)]
      (is (= :not-stratified (:type data))))))

(tu/deftest-kb two-cycles-through-one-rule-name-the-same-cycle-in-either-arrival-order
  ;; The refused rule excepts on q, and two stored rules conclude q from what it
  ;; concludes, so two cycles pass through it.  The refusal names one of them; the
  ;; labels carry handles, so each is read back as the rule's sentence.
  (tu/with-terms [base p q side CxCyc]
    (let [short    (vr/rule-sentence [(list p '?x)] (list q '?x))
          long     (vr/rule-sentence [(list p '?x) (list side '?x)] (list q '?x))
          named    (fn [first-rule second-rule]
                     (doseq [r [first-rule second-rule]]
                       (v/assert kb r CxCyc {:direction :forward}))
                     (let [by-label (into {} (for [r [short long]]
                                               [(str "rule#" (v/handle-of kb r CxCyc)) r]))
                           data     (tu/assert-refusal-data kb (except-rule (list q '?x) [(list base '?x)]
                                                                            (list p '?x))
                                                            CxCyc)]
                       (doseq [r [short long]] (v/retract! kb (v/handle-of kb r CxCyc)))
                       (mapv #(get by-label % %) (:cycle data))))
          ;; each pass allocates fresh handles, and the two cycles' order in a hash set
          ;; of handles varies with them, so six passes alternate the arrival order
          named-by (for [i (range 6)] (if (even? i) (named short long) (named long short)))]
      (is (every? seq named-by) "the rule closing the cycles is refused on every pass")
      (is (= 1 (count (set named-by)))))))

;; ---- the genl closure is part of the graph -------------------------------
;; DECISION: predicate dependence is not literal.  An exception on `flightless` is
;; satisfied by a stored `(penguin Opus)` when `(genl penguin flightless)`, so the
;; graph follows the spec closure the way the re-check trigger does.

(tu/deftest-kb a-cycle-that-closes-only-through-a-genl-subtype-is-refused
  (tu/with-terms [base flightless penguin p CxBird]
    (v/assert kb (list 'genl penguin flightless) CxBird)
    (is (v/assert kb (except-rule (list flightless '?x) [(list base '?x)] (list p '?x))
                  CxBird))
    (let [data (tu/assert-refusal-data kb (vr/rule-sentence [(list p '?x)] (list penguin '?x)) CxBird)]
      (testing "concluding a *subtype* of the exception's predicate closes the cycle"
        (is (= :not-stratified (:type data)))))))

(tu/deftest-kb without-the-genl-edge-the-same-two-rules-are-stratified
  ;; The control for the test above: identical rules, no genl edge, and the cycle
  ;; does not exist — so the refusal there is attributable to the subtype and not to
  ;; the structure of the rules.
  (tu/with-terms [base flightless penguin p CxBird]
    (is (v/assert kb (except-rule (list flightless '?x) [(list base '?x)] (list p '?x))
                  CxBird))
    (is (v/assert kb (vr/rule-sentence [(list p '?x)] (list penguin '?x)) CxBird {:direction :forward}))))

(tu/deftest-kb a-cycle-that-runs-through-a-negated-antecedent-is-refused
  ;; The antecedent index keys a negation by its body's predicate (`[:not flies]`) and
  ;; a *conclusion* is keyed by its outermost functor (`not`), so the dependency has to be
  ;; looked up under the spelling the concluders are filed by
  ;; (`rules/dependency-predicates`) or the edge "reads (not (flies …))" ->
  ;; "concludes (not (flies …))" is a lookup in an empty bucket and the cycle is
  ;; accepted.  It ends in an exception fixpoint that does not converge.
  (tu/with-terms [birdy flies grounded CxNeg]
    (is (v/assert kb (except-rule (list grounded '?x) [(list birdy '?x)]
                                  (list 'not (list flies '?x)))
                  CxNeg)
        "the first rule is fine: nothing concludes its exception's predicate yet")
    (let [data (tu/assert-refusal-data kb (vr/rule-sentence [(list birdy '?x) (list 'not (list flies '?x))]
                                                            (list grounded '?x))
                                       CxNeg)]
      (testing "reading the negation the excepted rule concludes closes the cycle"
        (is (= :not-stratified (:type data)))
        (is (str/includes? (cycle-text data) (str grounded)))))))

(tu/deftest-kb without-the-negation-the-same-two-rules-are-stratified
  ;; The control for the test above: the same shape written with a positive literal on
  ;; a predicate nothing else concludes, so there is no cycle to find and the refusal
  ;; there is attributable to the negation rather than to the structure of the rules.
  (tu/with-terms [birdy fliesNot grounded staysPut CxNeg]
    (is (v/assert kb (except-rule (list grounded '?x) [(list birdy '?x)] (list fliesNot '?x))
                  CxNeg))
    (is (v/assert kb (vr/rule-sentence [(list birdy '?x) (list staysPut '?x)]
                                       (list grounded '?x))
                  CxNeg {:direction :forward}))))

;; ---- positive recursion is not a cycle through negation ------------------
;; DECISION: "A purely positive cycle is ordinary recursion, which the engine
;; supports and bounds by depth."  Each test here keeps an unrelated excepted rule in
;; the KB so the graph has a negative edge somewhere and the walk actually runs —
;; without it the check short-circuits and the test would pass vacuously.

(defn- unrelated-excepted-rule!
  "An excepted rule sharing no predicate with anything else, asserted only so the
  stratification walk is not skipped."
  [kb context]
  (tu/with-terms [other otherBase otherExc]
    (v/assert kb (except-rule (list otherExc '?x) [(list otherBase '?x)] (list other '?x))
              context)))

(tu/deftest-kb direct-positive-recursion-is-accepted
  (tu/with-terms [path link CxRec]
    (unrelated-excepted-rule! kb CxRec)
    (testing "a rule whose antecedent is its own consequent's predicate is recursion"
      (is (v/assert kb (vr/rule-sentence [(list path '?x '?y) (list link '?y '?z)]
                                         (list path '?x '?z))
                    CxRec {:direction :forward})))))

(tu/deftest-kb mutual-positive-recursion-is-accepted
  (tu/with-terms [a b CxMut]
    (unrelated-excepted-rule! kb CxMut)
    (is (v/assert kb (vr/rule-sentence [(list a '?x)] (list b '?x)) CxMut {:direction :forward}))
    (testing "the rule closing the positive loop is accepted — it crosses no negation"
      (is (v/assert kb (vr/rule-sentence [(list b '?x)] (list a '?x)) CxMut {:direction :forward})))))

(tu/deftest-kb a-recursive-rule-may-carry-an-exception-on-something-outside-the-loop
  ;; The negative edge exists and leads out of the cycle rather than around it, so
  ;; the program is stratified: the exception's predicate is concluded by no rule.
  (tu/with-terms [path link tooLong CxRec]
    (is (v/assert kb (except-rule (list tooLong '?x)
                                  [(list path '?x '?y) (list link '?y '?z)]
                                  (list path '?x '?z))
                  CxRec))))

(defn- refusal
  "The :type assert throws for `sentence` in `context`, or :stored when assert stores it."
  [kb sentence context]
  (tu/refusal-type #(v/assert kb sentence context) :stored))

(defn- reflexive-reader
  "A rule concluding `(concluded ?x ?y)` where `(base ?x ?y)` holds and `(read ?x ?y)`
  is unknown.  `(reflexive read)` answers `(read a b)` where `a` and `b` name one
  equality class, so the rule reads the stored merges (docs/exceptions.md, \"The
  graph\")."
  [base read concluded]
  (vr/rule-sentence [(list base '?x '?y) (list 'unknown (list read '?x '?y))]
                    (list concluded '?x '?y)))

(defn- equality-rule
  "A rule concluding `(equality ?x ?y)` from `(from ?x ?y)`, forward-only or
  backward-only."
  [from equality direction]
  (list (if (= :backward direction) 'set/backwardRule 'set/forwardRule)
        (list 'implies (list from '?x '?y) (list equality '?x '?y))))

(tu/deftest-kb a-rule-concluding-an-equality-closes-a-cycle-through-a-reflexive-read
  (doseq [order [:reader-first :equality-first]]
    (tu/with-terms [baseP nearP qP CxRefl]
      (v/assert kb (list 'reflexive nearP) CxRefl)
      (let [reader (reflexive-reader baseP nearP qP)
            merge  (equality-rule qP 'equals :forward)
            [a b]  (if (= :reader-first order) [reader merge] [merge reader])]
        (testing "a merge of what the reader concludes can make the reader's unknown fail"
          (is (= :stored (refusal kb a CxRefl)) (str order))
          (is (= :not-stratified (refusal kb b CxRefl)) (str order)))))))

(tu/deftest-kb a-reflexive-read-reaches-every-predicate-above-the-reflexive-one
  (tu/with-terms [baseP nearP looseP qP CxRefl]
    (v/assert kb (list 'reflexive nearP) CxRefl)
    (v/assert kb (list 'genl nearP looseP) CxRefl)
    (testing "looseP holds the reflexive pairs of nearP through the genl edge"
      (is (= :stored (refusal kb (reflexive-reader baseP looseP qP) CxRefl)))
      (is (= :not-stratified (refusal kb (equality-rule qP 'sameAs :forward) CxRefl))))))

(tu/deftest-kb without-the-reflexive-declaration-the-same-two-rules-are-stratified
  (tu/with-terms [baseP nearP qP CxRefl]
    (is (= :stored (refusal kb (reflexive-reader baseP nearP qP) CxRefl)))
    (is (= :stored (refusal kb (equality-rule qP 'equals :forward) CxRefl)))))

(tu/deftest-kb a-backward-only-equality-rule-closes-no-cycle-through-a-reflexive-read
  (doseq [order [:reader-first :equality-first]]
    (tu/with-terms [baseP nearP qP CxRefl]
      (v/assert kb (list 'reflexive nearP) CxRefl)
      (let [reader (reflexive-reader baseP nearP qP)
            merge  (equality-rule qP 'equals :backward)
            [a b]  (if (= :reader-first order) [reader merge] [merge reader])]
        (testing "the reflexive prover reads stored merges, and a backward-only rule stores none"
          (is (= [:stored :stored] [(refusal kb a CxRefl) (refusal kb b CxRefl)])
              (str order)))))))

(tu/deftest-kb a-backward-only-equality-rule-does-not-hide-a-forward-one
  (doseq [backward-wide? [false true]]
    (tu/with-terms [baseP nearP qP mP wP CxRefl]
      (v/assert kb (list 'reflexive nearP) CxRefl)
      (let [narrow (list 'implies (list mP '?x '?y) (list 'equals '?x '?y))
            wide   (list 'implies (list 'and (list mP '?x '?y) (list wP '?x '?y))
                         (list 'equals '?x '?y))
            [bw fw] (if backward-wide? [wide narrow] [narrow wide])]
        (v/assert kb (list 'set/backwardRule bw) CxRefl)
        (v/assert kb (list 'set/forwardRule fw) CxRefl)
        (v/assert kb (reflexive-reader baseP nearP qP) CxRefl)
        (testing "each spelling puts a different one of the two equality rules first"
          (is (= :not-stratified
                 (refusal kb (vr/rule-sentence [(list qP '?x '?y)] (list mP '?x '?y)) CxRefl))
              (str "backward-wide? " backward-wide?)))))))

(tu/deftest-kb a-genl-edge-under-an-equality-relation-closes-a-cycle-through-a-reflexive-read
  (tu/with-terms [baseP nearP qP zSame CxRefl]
    (v/assert kb (list 'reflexive nearP) CxRefl)
    (is (= :stored (refusal kb (reflexive-reader baseP nearP qP) CxRefl)))
    (is (= :stored (refusal kb (equality-rule qP zSame :forward) CxRefl)))
    (testing "the edge makes every zSame conclusion a merge"
      (is (= :not-stratified (refusal kb (list 'genl zSame 'sameAs) CxRefl))))))

(tu/deftest-kb a-reflexive-mark-arriving-last-closes-the-cycle
  (doseq [[direction expected] [[:forward :not-stratified] [:backward :stored]]]
    (tu/with-terms [baseP nearP qP CxRefl]
      (is (= :stored (refusal kb (reflexive-reader baseP nearP qP) CxRefl)))
      (is (= :stored (refusal kb (equality-rule qP 'equals direction) CxRefl)))
      (testing "the mark lets the stored merges answer nearP"
        (is (= expected (refusal kb (list 'reflexive nearP) CxRefl)) (str direction))))))

(tu/deftest-kb a-genl-edge-above-a-reflexive-predicate-arriving-last-closes-the-cycle
  (doseq [[direction expected] [[:forward :not-stratified] [:backward :stored]]]
    (tu/with-terms [baseP nearP looseP qP CxRefl]
      (v/assert kb (list 'reflexive nearP) CxRefl)
      (is (= :stored (refusal kb (reflexive-reader baseP looseP qP) CxRefl)))
      (is (= :stored (refusal kb (equality-rule qP 'sameAs direction) CxRefl)))
      (testing "the edge puts the reflexive pairs of nearP into looseP"
        (is (= expected (refusal kb (list 'genl nearP looseP) CxRefl)) (str direction))))))

(tu/deftest-kb a-derived-reflexive-mark-closing-the-cycle-is-dropped
  (tu/with-terms [baseP nearP qP marked_relation CxRefl]
    (v/assert kb (list 'set/forwardRule (list 'implies (list marked_relation '?p)
                                              (list 'reflexive '?p)))
              CxRefl)
    (v/assert kb (reflexive-reader baseP nearP qP) CxRefl)
    (v/assert kb (equality-rule qP 'equals :forward) CxRefl)
    (is (= :stored (refusal kb (list marked_relation nearP) CxRefl)))
    (testing "the fact is stored and the mark it derives is not"
      (is (not (tax/has-prop? (reasoning/taxonomy kb) :reflexive nearP))))))

(tu/deftest-kb a-refused-derived-edge-returns-when-the-path-to-the-equality-relation-breaks
  (tu/with-terms [baseP nearP qP zSame mid seed_kind CxRefl]
    (v/assert kb (list 'reflexive nearP) CxRefl)
    (v/assert kb (reflexive-reader baseP nearP qP) CxRefl)
    (v/assert kb (equality-rule qP zSame :forward) CxRefl)
    (let [first-edge (v/assert kb (list 'genl zSame mid) CxRefl)
          derived?   #(tax/genl?-global (reasoning/taxonomy kb) mid 'sameAs)]
      (v/assert kb (list 'set/forwardRule (list 'implies (list seed_kind '?x)
                                                (list 'genl mid 'sameAs)))
                CxRefl)
      (v/assert kb (list seed_kind 'SeedExample) CxRefl)
      (testing "the derived edge would make every zSame conclusion a merge"
        (is (not (derived?))))
      (v/retract! kb first-edge)
      (testing "with zSame off the path to sameAs the derived edge is stored"
        (is (derived?))))))

(defn- engines-of [kb h] (:engines (p/get-sentex (:records kb) h)))

(defn- stored-cycle
  "The cycle through negation the stored rule at `h` lies on, read off the stored graph."
  [kb h]
  (let [node (#'checks/rule-graph-node kb h (p/get-sentex (:records kb) h))]
    (wff/negation-cycle (reasoning/taxonomy kb) (#'checks/stratification-readers kb nil) node)))

(tu/deftest-kb promoting-an-excepted-rule-to-forward-is-checked-whole
  (tu/with-terms [baseP nearP CxRefl]
    (let [mark     (v/assert kb (list 'reflexive nearP) CxRefl)
          rule     (list 'implies (list baseP '?x '?y) (list 'equals '?x '?y))
          backward (list 'exceptWhen (list nearP '?x '?y)
                         (list 'set/defaultRule (list 'set/backwardRule rule)))
          forward  (list 'set/defaultRule (list 'set/forwardRule rule))]
      (is (= :stored (refusal kb backward CxRefl)))
      (let [h (v/handle-of kb rule CxRefl)]
        (is (= :stored (refusal kb (list 'set/defaultRule (list 'set/backwardRule rule)) CxRefl))
            "the backward spelling again promotes nothing")
        (is (= :not-stratified (refusal kb forward CxRefl)))
        (testing "the refused promotion leaves the stored rule as it was"
          (is (= h (v/handle-of kb rule CxRefl)))
          (is (= #{:backward} (disj (engines-of kb h) :one-justification)))
          (is (seq (provers/rule-exceptions kb h)))
          (is (nil? (stored-cycle kb h))))
        (testing "without the mark the same promotion stores on the same handle"
          (v/retract! kb mark)
          (is (= h (v/assert kb forward CxRefl)))
          (is (contains? (engines-of kb h) :forward)))))))

(tu/deftest-kb an-excepted-backward-rule-after-the-forward-one-is-refused
  (tu/with-terms [baseP nearP CxRefl]
    (v/assert kb (list 'reflexive nearP) CxRefl)
    (let [rule (list 'implies (list baseP '?x '?y) (list 'equals '?x '?y))]
      (is (= :stored (refusal kb (list 'set/defaultRule (list 'set/forwardRule rule)) CxRefl)))
      (is (= :not-stratified
             (refusal kb (list 'exceptWhen (list nearP '?x '?y)
                               (list 'set/defaultRule (list 'set/backwardRule rule)))
                      CxRefl))))))

;; ---- a refused rule stores nothing ---------------------------------------

(tu/deftest-kb a-refused-rule-leaves-no-partial-state
  ;; The check runs before anything is written, so there is nothing to unwind.  The
  ;; neutral fixture makes the same claim for the namespace as a whole; this asserts it
  ;; of the refusal itself, where a half-stored rule would also leave a stale posting
  ;; in the rule and exception indexes.
  (tu/with-terms [base p q CxCyc]
    (v/assert kb (except-rule (list q '?x) [(list base '?x)] (list p '?x)) CxCyc)
    (let [before-sx (tu/sentex-ids kb)
          before-dd (tu/justification-ids kb)
          data      (tu/assert-refusal-data kb (except-rule (list p '?x) [(list base '?x)] (list q '?x))
                                            CxCyc)]
      (is (= :not-stratified (:type data)))
      (is (= before-sx (tu/sentex-ids kb))    "no sentex was stored")
      (is (= before-dd (tu/justification-ids kb)) "no justification was stored")
      (testing "and the refused rule is not reachable as knowledge"
        ;; the whole `(exceptWhen ..)` was refused before the bare rule was stored, so
        ;; the rule concluding q is not there (the surviving first rule's *exception*
        ;; legitimately mentions q, so probe the refused rule's own form)
        (is (nil? (v/handle-of kb (vr/rule-sentence [(list base '?x)] (list q '?x))
                               CxCyc)))))))
