;; SPDX-License-Identifier: SSPL-1.0
;; Copyright © 2026 Vaelii LLC and the Vaelii contributors.
(ns vaelii.inherit-forward-test
  "Forward chaining on a claim nobody stored.

  `(transitiveInArgInverse typeLargerThan 1 genl)` beside `(typeLargerThan dog cat)` licenses
  `(typeLargerThan chihuahua maine_coon)`, and a rule over `typeLargerThan` fires on it
  (docs/inherit.md, \"Forward chaining on a claim nobody stored\").  The firing names
  the stated claim, the declaration and the reach edges, so most tests below are about
  that list: `why` reads it back, retraction walks it, and placement is computed from it."
  (:require [clojure.set :as set]
            [clojure.test :refer [is testing use-fixtures]]
            [clojure.walk :as walk]
            [vaelii.core :as v]
            [vaelii.impl.chain :as chain]
            [vaelii.impl.inherit :as inherit]
            [vaelii.impl.jtms :as jtms]
            [vaelii.impl.protocols :as p]
            [vaelii.impl.settle :as settle]
            [vaelii.impl.types.reasoning :as reasoning]
            [vaelii.test-util :as tu]))

(use-fixtures :each (tu/neutral-fresh tu/fresh))

(def ^:private ctx 'CxUniverse)

(defn- holds?
  "Does the KB **hold** this sentence — is it in what the fixpoint derived, rather than
  what a prover would re-derive on demand?  The half of the disagreement this whole
  namespace is about."
  [kb s]
  (boolean (seq (v/sentexes-matching kb s ctx))))

(defn- kinds!
  "dog ⊃ {golden_retriever chihuahua}, cat ⊃ {maine_coon siamese}."
  [kb {:keys [dog cat gr chi mc sia]}]
  (v/with-deferred-settle kb
    (doseq [[sub sup] [[gr dog] [chi dog] [mc cat] [sia cat]]]
      (v/assert kb (list 'genl sub sup) ctx))))

(defn- preserving!
  "Both positions of `pred` preserved along genl, and the asymmetry that gives a
  converse the standing to deny an inherited claim."
  [kb pred]
  (v/with-deferred-settle kb
    (v/assert kb (list 'asymmetric pred) ctx)
    (v/assert kb (list 'transitiveInArgInverse pred 1 'genl) ctx)
    (v/assert kb (list 'transitiveInArgInverse pred 2 'genl) ctx)))

;; ---- the disagreement itself ---------------------------------------------

(tu/deftest-kb the-two-entry-points-give-the-same-answer
  (tu/with-terms [dog_t cat_t golden_retriever_t maine_coon_t chihuahua_t siamese_t
                  typeLargerThan outweighs]
    (kinds! kb {:dog dog_t :cat cat_t :gr golden_retriever_t
                :chi chihuahua_t :mc maine_coon_t :sia siamese_t})
    (preserving! kb typeLargerThan)
    (v/assert kb (list typeLargerThan dog_t cat_t) ctx)
    (v/assert kb (list 'implies (list typeLargerThan '?x '?y) (list outweighs '?x '?y)) ctx {:direction :forward})
    (testing "the stored antecedent, which always fired"
      (is (holds? kb (list outweighs dog_t cat_t)))
      (is (v/ask? kb (list outweighs dog_t cat_t) ctx)))
    (testing "and the inherited one, which is the point"
      (is (holds? kb (list outweighs chihuahua_t maine_coon_t)))
      (is (v/ask? kb (list outweighs chihuahua_t maine_coon_t) ctx)))
    (testing "every tuple the claim licenses, and no tuple it does not"
      (is (= 9 (count (v/sentexes-matching kb (list outweighs '?x '?y) ctx)))
          "3 terms below-or-at dog × 3 below-or-at cat")
      (is (not (holds? kb (list outweighs maine_coon_t chihuahua_t)))
          "preservation runs down the edges, never back up them"))))

(tu/deftest-kb the-firing-names-the-claim-the-declaration-and-the-edges
  (tu/with-terms [dog_t cat_t golden_retriever_t maine_coon_t chihuahua_t siamese_t
                  typeLargerThan outweighs]
    (kinds! kb {:dog dog_t :cat cat_t :gr golden_retriever_t
                :chi chihuahua_t :mc maine_coon_t :sia siamese_t})
    (preserving! kb typeLargerThan)
    (v/assert kb (list typeLargerThan dog_t cat_t) ctx)
    (v/assert kb (list 'implies (list typeLargerThan '?x '?y) (list outweighs '?x '?y)) ctx {:direction :forward})
    (let [w (tu/why-root kb (v/handle-of kb (list outweighs chihuahua_t maine_coon_t) ctx))
          reasons (into #{} (comp (mapcat :because) (map :sentence)) (:support w))]
      (is (:believed? w))
      (testing "the actual reasons, and the reader can read them"
        (is (contains? reasons (list typeLargerThan dog_t cat_t)))
        (is (contains? reasons (list 'genl chihuahua_t dog_t)))
        (is (contains? reasons (list 'genl maine_coon_t cat_t))))
      (testing "and the declarations, which license the move and are as retractable"
        (is (contains? reasons (list 'transitiveInArgInverse typeLargerThan 1 'genl)))
        (is (contains? reasons (list 'transitiveInArgInverse typeLargerThan 2 'genl))))
      (testing "nothing else — a witness, not a transcript"
        (is (= 5 (count reasons)) (pr-str reasons))))))

(tu/deftest-kb a-firing-over-a-preserved-transitive-predicate-rests-on-both-relations
  ;; `(locatedIn Piston House)` composes `partOf` with `locatedIn`'s own transitivity, so
  ;; the firing over it names the claim, the edges of both relations, the declaration and
  ;; `(transitive locatedIn)`, and retracting a `partOf` edge withdraws it.
  (tu/with-terms [partOf locatedIn housed Piston Engine Car Garage House]
    (v/with-deferred-settle kb
      (v/assert kb (list 'transitive partOf) ctx)
      (v/assert kb (list 'transitive locatedIn) ctx)
      (v/assert kb (list 'transitiveInArgInverse locatedIn 1 partOf) ctx)
      (v/assert kb (list partOf Piston Engine) ctx)
      (v/assert kb (list partOf Engine Car) ctx)
      (v/assert kb (list locatedIn Car Garage) ctx)
      (v/assert kb (list locatedIn Garage House) ctx)
      (v/assert kb (list 'implies (list locatedIn '?x House) (list housed '?x)) ctx
                {:direction :forward}))
    (is (holds? kb (list housed Piston)))
    (let [w       (tu/why-root kb (v/handle-of kb (list housed Piston) ctx))
          reasons (into #{} (comp (mapcat :because) (map :sentence)) (:support w))]
      (is (some #(and (contains? % (list partOf Engine Car))
                      (contains? % (list locatedIn Car Garage))
                      (contains? % (list 'transitive locatedIn))
                      (contains? % (list 'transitiveInArgInverse locatedIn 1 partOf)))
                (map #(into #{} (map :sentence) (:because %)) (:support w)))
          (pr-str reasons)))
    (v/retract! kb (v/handle-of kb (list partOf Engine Car) ctx))
    (is (not (holds? kb (list housed Piston))))
    (is (holds? kb (list housed Car)))))

(tu/deftest-kb a-claim-stated-at-the-tuple-is-justified-once
  ;; The diagonal.  `witness-terms` is reflexive, so the stored claim is among the
  ;; claims bearing on its own tuple — and it already has the ordinary matcher's
  ;; justification.  A second one resting on nothing new would be manufactured.
  (tu/with-terms [dog_t cat_t golden_retriever_t maine_coon_t chihuahua_t siamese_t
                  typeLargerThan outweighs]
    (kinds! kb {:dog dog_t :cat cat_t :gr golden_retriever_t
                :chi chihuahua_t :mc maine_coon_t :sia siamese_t})
    (preserving! kb typeLargerThan)
    (v/assert kb (list typeLargerThan dog_t cat_t) ctx)
    (v/assert kb (list 'implies (list typeLargerThan '?x '?y) (list outweighs '?x '?y)) ctx {:direction :forward})
    (let [w (tu/why-root kb (v/handle-of kb (list outweighs dog_t cat_t) ctx))]
      (is (= 1 (count (:support w))))
      (is (= [(list typeLargerThan dog_t cat_t)]
             (mapv :sentence (:because (first (:support w)))))
          "the stored claim alone, with no edge and no declaration beneath it"))))

;; ---- retraction reaches it ----------------------------------------------

(tu/deftest-kb retracting-any-reason-withdraws-the-conclusion
  (tu/with-terms [dog_t cat_t golden_retriever_t maine_coon_t chihuahua_t siamese_t
                  typeLargerThan outweighs]
    (kinds! kb {:dog dog_t :cat cat_t :gr golden_retriever_t
                :chi chihuahua_t :mc maine_coon_t :sia siamese_t})
    (preserving! kb typeLargerThan)
    (v/assert kb (list typeLargerThan dog_t cat_t) ctx)
    (v/assert kb (list 'implies (list typeLargerThan '?x '?y) (list outweighs '?x '?y)) ctx {:direction :forward})
    (let [goal (list outweighs chihuahua_t maine_coon_t)]
      (doseq [reason [(list 'genl chihuahua_t dog_t)
                      (list 'genl maine_coon_t cat_t)
                      (list typeLargerThan dog_t cat_t)
                      (list 'transitiveInArgInverse typeLargerThan 1 'genl)]]
        (testing (str "retracting " (pr-str reason))
          (let [h (v/handle-of kb reason ctx)]
            (v/retract! kb h)
            (is (not (holds? kb goal)))
            (v/assert kb reason ctx)
            (is (holds? kb goal) "and re-asserting brings it back")))))
    (testing "and the rule, which every firing rests on"
      (let [r (list 'set/forwardRule (list 'implies (list typeLargerThan '?x '?y) (list outweighs '?x '?y)))]
        (v/retract! kb (v/handle-of kb r ctx))
        (is (empty? (v/sentexes-matching kb (list outweighs '?x '?y) ctx)))
        (v/assert kb r ctx)
        (is (holds? kb (list outweighs chihuahua_t maine_coon_t)))))))

(tu/deftest-kb an-untouched-pair-survives-a-retraction-that-takes-its-neighbour
  (tu/with-terms [dog_t cat_t golden_retriever_t maine_coon_t chihuahua_t siamese_t
                  typeLargerThan outweighs]
    (kinds! kb {:dog dog_t :cat cat_t :gr golden_retriever_t
                :chi chihuahua_t :mc maine_coon_t :sia siamese_t})
    (preserving! kb typeLargerThan)
    (v/assert kb (list typeLargerThan dog_t cat_t) ctx)
    (v/assert kb (list 'implies (list typeLargerThan '?x '?y) (list outweighs '?x '?y)) ctx {:direction :forward})
    (v/retract! kb (v/handle-of kb (list 'genl chihuahua_t dog_t) ctx))
    (is (not (holds? kb (list outweighs chihuahua_t maine_coon_t))))
    (is (holds? kb (list outweighs golden_retriever_t maine_coon_t))
        "the edge it did not travel is still there")
    (is (holds? kb (list outweighs dog_t cat_t)))))

;; ---- withdrawal with nothing retracted ----------------------------------

(tu/deftest-kb a-more-specific-contrary-claim-withdraws-the-conclusion
  ;; The case the antecedents cannot express: every one of them is still stored and
  ;; believed, and a claim about a *narrower* pair has undercut what they licensed.
  (tu/with-terms [dog_t cat_t golden_retriever_t maine_coon_t chihuahua_t siamese_t
                  typicallyLargerThan outweighs]
    (kinds! kb {:dog dog_t :cat cat_t :gr golden_retriever_t
                :chi chihuahua_t :mc maine_coon_t :sia siamese_t})
    (preserving! kb typicallyLargerThan)
    (v/assert kb (list typicallyLargerThan dog_t cat_t) ctx)
    (v/assert kb (list 'implies (list typicallyLargerThan '?x '?y)
                       (list outweighs '?x '?y))
              ctx {:direction :forward})
    (is (holds? kb (list outweighs chihuahua_t maine_coon_t)))
    (let [specific (list typicallyLargerThan maine_coon_t chihuahua_t)]
      (v/assert kb specific ctx)
      (testing "the general claim stops firing for that pair, and nothing was retracted"
        (is (not (holds? kb (list outweighs chihuahua_t maine_coon_t))))
        (is (not (v/ask? kb (list outweighs chihuahua_t maine_coon_t) ctx))
            "and the two entry points still agree")
        (is (v/believed? kb (v/handle-of kb (list typicallyLargerThan dog_t cat_t) ctx))
            "the general claim is undercut for one pair, not defeated"))
      (testing "the pairs it says nothing about are untouched"
        (is (holds? kb (list outweighs golden_retriever_t maine_coon_t)))
        (is (holds? kb (list outweighs dog_t cat_t))))
      (testing "and the specific claim fires in its own direction"
        (is (holds? kb (list outweighs maine_coon_t chihuahua_t))))
      (testing "retracting it brings the inherited conclusion back"
        (v/retract! kb (v/handle-of kb specific ctx))
        (is (holds? kb (list outweighs chihuahua_t maine_coon_t)))
        (is (v/ask? kb (list outweighs chihuahua_t maine_coon_t) ctx))))))

(tu/deftest-kb an-edge-bringing-a-contrary-claim-into-reach-withdraws-the-conclusion
  ;; The contrary claim is stored first, about a kind nothing links the chihuahua to; the
  ;; edge arriving last is what puts it in the pair's reach, and it names neither
  ;; argument of the claim.
  (tu/with-terms [dog_t cat_t golden_retriever_t maine_coon_t chihuahua_t siamese_t toy_t
                  typicallyLargerThan outweighs]
    (kinds! kb {:dog dog_t :cat cat_t :gr golden_retriever_t
                :chi chihuahua_t :mc maine_coon_t :sia siamese_t})
    (preserving! kb typicallyLargerThan)
    (v/assert kb (list typicallyLargerThan dog_t cat_t) ctx)
    (v/assert kb (list 'implies (list typicallyLargerThan '?x '?y)
                       (list outweighs '?x '?y))
              ctx {:direction :forward})
    (v/assert kb (list typicallyLargerThan maine_coon_t toy_t) ctx)
    (is (holds? kb (list outweighs chihuahua_t maine_coon_t)) "out of the claim's reach")
    (v/assert kb (list 'genl chihuahua_t toy_t) ctx)
    (is (not (holds? kb (list outweighs chihuahua_t maine_coon_t))))
    (is (not (v/ask? kb (list outweighs chihuahua_t maine_coon_t) ctx)))
    (is (holds? kb (list outweighs golden_retriever_t maine_coon_t)))))

(defn- redecided
  "How many justifications `f` puts in front of `chain/justification-excepted?`."
  [f]
  (let [n (atom 0), orig chain/justification-excepted?]
    (with-redefs-fn {#'chain/justification-excepted? (fn [kb j] (swap! n inc) (orig kb j))}
      (fn [] (f) @n))))

(tu/deftest-kb a-claim-arriving-re-decides-only-the-firings-it-can-bear-on
  ;; docs/exceptions.md, "Two withdrawals a firing carries": a claim moves only goals
  ;; whose arguments it names or licenses, so the firings over unrelated kinds stand
  (tu/with-terms [typicallyLargerThan outweighs]
    (preserving! kb typicallyLargerThan)
    (v/assert kb (list 'implies (list typicallyLargerThan '?x '?y)
                       (list outweighs '?x '?y))
              ctx {:direction :forward})
    (dotimes [_ 8]
      (v/assert kb (list typicallyLargerThan (tu/tmp-type "big") (tu/tmp-type "small")) ctx))
    (let [[a b] [(tu/tmp-type "big") (tu/tmp-type "small")]
          n     (redecided #(v/assert kb (list typicallyLargerThan a b) ctx))]
      (is (<= n 1) (str n " firings re-decided"))
      (is (holds? kb (list outweighs a b))))))

;; ---- the relation is a parameter ----------------------------------------

(tu/deftest-kb a-fact-relation-carries-a-firing-the-same-way
  ;; No types in sight: the reach is walked over stored `tangiblePartOf` facts, and the
  ;; justification names those facts and the `(transitive tangiblePartOf)` that licensed
  ;; closing them.
  (tu/with-terms [tangiblePartOf needs_maintenance schedule Car Engine Piston]
    (v/with-deferred-settle kb
      (v/assert kb (list 'transitive tangiblePartOf) ctx)
      (v/assert kb (list 'transitiveInArgInverse needs_maintenance 1 tangiblePartOf) ctx)
      (v/assert kb (list tangiblePartOf Engine Car) ctx)
      (v/assert kb (list tangiblePartOf Piston Engine) ctx))
    (v/assert kb (list needs_maintenance Car) ctx)
    (v/assert kb (list 'implies (list needs_maintenance '?x) (list schedule '?x)) ctx {:direction :forward})
    (is (holds? kb (list schedule Piston)) "two hops down the part chain")
    (is (v/ask? kb (list schedule Piston) ctx))
    (let [reasons (into #{}
                        (comp (mapcat :because) (map :sentence))
                        (:support (tu/why-root kb (v/handle-of kb (list schedule Piston) ctx))))]
      (is (contains? reasons (list needs_maintenance Car)))
      (is (contains? reasons (list tangiblePartOf Piston Engine)))
      (is (contains? reasons (list tangiblePartOf Engine Car)))
      (is (contains? reasons (list 'transitive tangiblePartOf))
          "read at use, so a firing that rests on it says so"))
    (testing "and withdrawing the transitivity withdraws what it closed"
      (v/retract! kb (v/handle-of kb (list 'transitive tangiblePartOf) ctx))
      (is (not (holds? kb (list schedule Piston))))
      (is (holds? kb (list schedule Car)) "the stated claim is untouched"))))

(tu/deftest-kb a-declaration-derived-inside-a-run-licenses-the-joins-after-it
  ;; The forward path asks every preserved-antecedent question only when "this KB
  ;; declares any preservation at all", a presence check cached per chaining run
  ;; (`chain/*declarations-cell*`).  A run can *derive* the declaration — here one fact
  ;; fires two rules that conclude both `transitiveInArgInverse`s — and everything the same run
  ;; joins after that placement has to see it: the declaration datum's own re-join of the
  ;; rules it moved, and any later datum's ordinary trigger.  A cache read once at the
  ;; start of the run and never forgotten answers "none" to both.
  (tu/with-terms [dog_t cat_t golden_retriever_t maine_coon_t chihuahua_t siamese_t
                  typeLargerThan outweighs preservesBoth]
    (kinds! kb {:dog dog_t :cat cat_t :gr golden_retriever_t
                :chi chihuahua_t :mc maine_coon_t :sia siamese_t})
    (let [quiet {:chain? false}
          _     (v/assert kb (list 'asymmetric typeLargerThan) ctx quiet)
          _     (v/assert kb (list typeLargerThan dog_t cat_t) ctx quiet)
          rh    (v/assert kb (list 'set/forwardRule (list 'implies (list typeLargerThan '?x '?y) (list outweighs '?x '?y)))
                          ctx quiet)
          ;; a firing concludes a `transitiveInArgInverse` only from forced-monotonic antecedents
          _     (v/assert kb (list 'forced_monotonic_predicate preservesBoth) ctx quiet)
          _     (v/assert kb (list 'set/forwardRule (list 'implies (list preservesBoth '?p)
                                                          (list 'transitiveInArgInverse '?p 1 'genl))) ctx quiet)
          _     (v/assert kb (list 'set/forwardRule (list 'implies (list preservesBoth '?p)
                                                          (list 'transitiveInArgInverse '?p 2 'genl))) ctx quiet)
          fh    (v/assert kb (list preservesBoth typeLargerThan) ctx quiet)]
      (testing "nothing has chained yet"
        (is (not (holds? kb (list outweighs dog_t cat_t)))))
      ;; One run, seeded in this order: the rule datum joins first and asks the presence check
      ;; while no declaration exists; the fact datum then derives both declarations,
      ;; whose own datums re-join the rule — under the same run's cache.
      (chain/chain-all kb [rh fh] nil)
      (settle/settle kb)
      (testing "the declarations were derived inside the run"
        (is (holds? kb (list 'transitiveInArgInverse typeLargerThan 1 'genl)))
        (is (holds? kb (list 'transitiveInArgInverse typeLargerThan 2 'genl))))
      (testing "and the joins after them inherit"
        (is (holds? kb (list outweighs dog_t cat_t)))
        (is (holds? kb (list outweighs chihuahua_t maine_coon_t)))
        (is (= 9 (count (v/sentexes-matching kb (list outweighs '?x '?y) ctx))))))))

(tu/deftest-kb a-transitiveInArg-declaration-fires-upward
  (tu/with-terms [dog_t animal_t thing_t hasA aboutIt]
    (v/with-deferred-settle kb
      (v/assert kb (list 'genl dog_t animal_t) ctx)
      (v/assert kb (list 'genl animal_t thing_t) ctx)
      (v/assert kb (list 'transitiveInArg hasA 1 'genl) ctx))
    (v/assert kb (list hasA dog_t) ctx)
    (v/assert kb (list 'implies (list hasA '?x) (list aboutIt '?x)) ctx {:direction :forward})
    (is (holds? kb (list aboutIt animal_t)) "one edge up")
    (is (holds? kb (list aboutIt thing_t)) "and two")
    (is (holds? kb (list aboutIt dog_t)) "the stated one, by the ordinary matcher")))

(tu/deftest-kb a-context-argument-carries-a-firing-down-the-lattice
  ;; The relation can be the context hierarchy: preserved along `genlCx`, a claim
  ;; naming a wide context fires for the contexts below it, off the same cached closure
  ;; the backward entry point walks (`inherit_test`).
  (tu/with-terms [appliesIn noticed TheDecree CxWide CxNarrow]
    (v/with-deferred-settle kb
      (v/assert kb (list 'genlCx CxWide ctx) ctx)
      (v/assert kb (list 'genlCx CxNarrow CxWide) ctx)
      (v/assert kb (list 'transitiveInArgInverse appliesIn 2 'genlCx) ctx))
    (v/assert kb (list appliesIn TheDecree CxWide) ctx)
    (v/assert kb (list 'implies (list appliesIn TheDecree '?c) (list noticed '?c)) ctx {:direction :forward})
    (testing "the subcontext, by inheritance — and both entry points agree on it"
      (is (holds? kb (list noticed CxNarrow)))
      (is (v/ask? kb (list noticed CxNarrow) ctx)))
    (testing "the stated one, by the ordinary matcher"
      (is (holds? kb (list noticed CxWide)))
      (is (v/ask? kb (list noticed CxWide) ctx)))
    (testing "and nothing upward, through either entry point"
      (is (not (holds? kb (list noticed ctx))))
      (is (not (v/ask? kb (list noticed ctx) ctx))))
    (testing "the firing rests on the edge it travelled"
      (v/retract! kb (v/handle-of kb (list 'genlCx CxNarrow CxWide) ctx))
      (is (not (holds? kb (list noticed CxNarrow)))
          "retracting the lattice edge withdraws the conclusion")
      (v/assert kb (list 'genlCx CxNarrow CxWide) ctx)
      (is (holds? kb (list noticed CxNarrow))
          "and the edge arriving last reconnects and re-fires it"))))

(tu/deftest-kb a-defeated-witness-with-a-surviving-route-keeps-the-entry-points-agreeing
  ;; `supports-for` names one witness per reader, and arbitration can defeat that witness with no
  ;; sentence arriving or leaving: the denial lands where it sees nothing, and a lattice
  ;; edge arriving later exposes the pair.  The firing has to re-derive through the route
  ;; the named witness did not travel, in the very settle that defeated it, or the
  ;; fixpoint holds less than the backward entry point still proves.
  ;;
  ;;   CxUniverse   (transitiveInArgInverse typeLargerThan 1 genl)  (typeLargerThan dog_t cat_t)
  ;;    ├─ CxA      (genl chi_t mid_t) (genl mid_t dog_t)   the long route
  ;;    │           (genl chi_t dog_t)                      the short route, the witness
  ;;    └─ CxB      (not (genl chi_t dog_t))  monotonic
  ;;
  ;; Both routes are stated in CxA, so they place the conclusion in the same context and
  ;; the shorter one is the witness (`taxonomy/general-reach-supports`).
  (tu/with-terms [dog_t mid_t chi_t cat_t typeLargerThan noted CxA CxB]
    (v/with-deferred-settle kb
      (v/assert kb (list 'genlCx CxA 'CxUniverse) 'CxUniverse)
      (v/assert kb (list 'genlCx CxB 'CxUniverse) 'CxUniverse)
      (v/assert kb (list 'genl mid_t dog_t) CxA)
      (v/assert kb (list 'genl chi_t mid_t) CxA)
      (v/assert kb (list 'genl chi_t dog_t) CxA)
      (v/assert kb (list 'transitiveInArgInverse typeLargerThan 1 'genl) 'CxUniverse)
      (v/assert kb (list typeLargerThan dog_t cat_t) 'CxUniverse))
    (v/assert kb (list 'implies (list typeLargerThan '?x '?y) (list noted '?x '?y))
              'CxUniverse {:direction :forward})
    (let [goal (list noted chi_t cat_t)]
      (is (seq (v/sentexes-matching kb goal CxA))
          "the firing lands beside the edges it named")
      (testing "the denial lands where it sees nothing, and nothing moves"
        (v/assert kb (list 'not (list 'genl chi_t dog_t)) CxB {:strength :monotonic})
        (is (seq (v/sentexes-matching kb goal CxA))))
      (testing "the lattice edge exposes the pair, and the firing re-derives on the
                surviving route in the settle that defeated its witness"
        ;; The edge makes CxA see the denial, so CxA — the witness's own context — is the
        ;; vantage and the defeat reaches every reader of the witness.  An edge the other
        ;; way would make CxB the vantage, and the witness would stay believed in CxA
        ;; (docs/nmtms.md, "A defeat is scoped to its vantage").
        (v/assert kb (list 'genlCx CxA CxB) 'CxUniverse)
        (is (v/ask? kb (list typeLargerThan chi_t cat_t) CxA)
            "the backward entry point still proves the claim through the long route")
        (is (seq (v/sentexes-matching kb goal CxA))
            "and the fixpoint holds it again, on the route that survived")
        (is (v/ask? kb goal CxA) "both entry points agree with the prover")))))

(tu/deftest-kb the-witness-is-the-route-that-places-the-conclusion-highest
  ;; A reachability with two routes carries one witness, and which one it is decides where
  ;; the conclusion lives.  The route through the general context is taken even where it is
  ;; longer, so the firing is placed above both routes' specific contexts and every reader
  ;; of either route holds it (docs/contexts.md, "The consumers, and what each of them may
  ;; reach").
  ;;
  ;;   CxUniverse   (genl mid_t dog_t) (genl chi_t mid_t)   the long route
  ;;                (transitiveInArgInverse typeLargerThan 1 genl)  (typeLargerThan dog_t cat_t)
  ;;    └─ CxA      (genl chi_t dog_t)                      the short route
  ;;         └─ CxB (not (genl chi_t dog_t))  monotonic
  (doseq [long-first? [true false]]
    (testing (if long-first? "the long route arrives first" "the short route arrives first")
      (tu/with-terms [dog_t mid_t chi_t cat_t typeLargerThan noted CxA CxB]
        (let [long! #(do (v/assert kb (list 'genl mid_t dog_t) 'CxUniverse)
                         (v/assert kb (list 'genl chi_t mid_t) 'CxUniverse))
              short! #(v/assert kb (list 'genl chi_t dog_t) CxA)
              goal   (list noted chi_t cat_t)]
          (v/with-deferred-settle kb
            (v/assert kb (list 'genlCx CxA 'CxUniverse) 'CxUniverse)
            (v/assert kb (list 'genlCx CxB CxA) 'CxUniverse)
            (v/assert kb (list 'transitiveInArgInverse typeLargerThan 1 'genl) 'CxUniverse)
            (v/assert kb (list typeLargerThan dog_t cat_t) 'CxUniverse)
            (v/assert kb (list 'implies (list typeLargerThan '?x '?y) (list noted '?x '?y))
                      'CxUniverse {:direction :forward}))
          (if long-first? (do (long!) (short!)) (do (short!) (long!)))
          (testing "the conclusion is placed where the long route is visible"
            (is (seq (v/sentexes-matching kb goal 'CxUniverse))))
          (testing "and rests on the long route's two edges, not on the short one"
            (let [reasons (into #{}
                                (comp (mapcat :because) (map :sentence))
                                (:support (tu/why-root kb (v/handle-of kb goal 'CxUniverse))))]
              (is (contains? reasons (list 'genl mid_t dog_t)))
              (is (contains? reasons (list 'genl chi_t mid_t)))
              (is (not (contains? reasons (list 'genl chi_t dog_t))))))
          (testing "and every reader holds it, in either arrival order"
            (is (v/ask? kb goal 'CxUniverse))
            (is (v/ask? kb goal CxA))
            (is (v/ask? kb goal CxB)))
          (testing "a clash below the general context moves no reader's answer"
            (v/assert kb (list 'not (list 'genl chi_t dog_t)) CxB {:strength :monotonic})
            (is (v/ask? kb goal 'CxUniverse))
            (is (v/ask? kb goal CxA))
            (is (v/ask? kb goal CxB) "CxB sees the long route and reads the conclusion"))
          (testing "and retracting it moves no reader's answer back"
            (v/retract! kb (v/handle-of kb (list 'not (list 'genl chi_t dog_t)) CxB))
            (is (v/ask? kb goal 'CxUniverse))
            (is (v/ask? kb goal CxA))
            (is (v/ask? kb goal CxB))))))))

(defn- two-route-lattice!
  "The lattice above without the clash: the long route `chi → mid → dog` in CxUniverse,
  the short route `chi → dog` in CxA, CxB below CxA.  `routes` names which of the two are
  asserted, in that order."
  [kb {:keys [dog_t mid_t chi_t cat_t typeLargerThan noted CxA CxB]} routes]
  (v/with-deferred-settle kb
    (v/assert kb (list 'genlCx CxA 'CxUniverse) 'CxUniverse)
    (v/assert kb (list 'genlCx CxB CxA) 'CxUniverse)
    (v/assert kb (list 'transitiveInArgInverse typeLargerThan 1 'genl) 'CxUniverse)
    (v/assert kb (list typeLargerThan dog_t cat_t) 'CxUniverse)
    (v/assert kb (list 'implies (list typeLargerThan '?x '?y) (list noted '?x '?y))
              'CxUniverse {:direction :forward}))
  (doseq [r routes]
    (case r
      :long  (do (v/assert kb (list 'genl mid_t dog_t) 'CxUniverse)
                 (v/assert kb (list 'genl chi_t mid_t) 'CxUniverse))
      :short (v/assert kb (list 'genl chi_t dog_t) CxA))))

(defn- two-route-reading
  "Where `(noted chi cat)` is stored, and what CxUniverse, CxA and CxB each answer."
  [kb {:keys [chi_t cat_t noted CxA CxB]}]
  (let [goal    (list noted chi_t cat_t)
        readers ['CxUniverse CxA CxB]]
    {:stored  (mapv #(some? (v/handle-of kb goal %)) readers)
     :answers (mapv #(v/ask? kb goal %) readers)}))

(tu/deftest-kb retracting-either-route-leaves-what-a-kb-built-without-it-holds
  ;; The short route first stores the firing twice — once over the short route in CxA, and
  ;; again in CxUniverse when the long route arrives — and the long route first stores it
  ;; once.  Retracting either route from either order leaves the store and every reader's
  ;; answer that a KB built with only the other route holds.
  (doseq [order    [[:long :short] [:short :long]]
          retracted [:long :short]]
    (testing (str (name (first order)) " route first, the " (name retracted) " route retracted")
      (let [kept (first (remove #{retracted} order))
            terms (fn [] (zipmap [:dog_t :mid_t :chi_t :cat_t :typeLargerThan :noted :CxA :CxB]
                                 (map #(tu/fresh-term (tu/term-role %) %)
                                      '[dog_t mid_t chi_t cat_t typeLargerThan noted CxA CxB])))
            built (terms)
            alone (terms)]
        (two-route-lattice! kb built order)
        (let [{:keys [dog_t mid_t chi_t CxA]} built]
          (doseq [[s c] (if (= :long retracted)
                          [[(list 'genl mid_t dog_t) 'CxUniverse]
                           [(list 'genl chi_t mid_t) 'CxUniverse]]
                          [[(list 'genl chi_t dog_t) CxA]])]
            (v/retract! kb (v/handle-of kb s c))))
        (two-route-lattice! kb alone [kept])
        (is (= (two-route-reading kb alone) (two-route-reading kb built)))))))

(tu/deftest-kb a-reader-that-loses-the-long-route-reads-the-conclusion-in-either-order
  ;; A scoped defeat of the long route at CxA hides that route there, while CxA still
  ;; reaches chi → dog over its own edge, so CxA reads the CxUniverse firing over it
  ;; (exc/rerouted).  The short route first stored a firing in CxA before the long route
  ;; arrived, and it is kept rather than retired (docs/defenses.md, "A firing placed over a
  ;; lower route is not retired"); the long route first stores the CxUniverse firing alone.
  (doseq [order [[:short :long] [:long :short]]]
    (testing (str (name (first order)) " route first")
      (tu/with-terms [dog_t mid_t chi_t cat_t typeLargerThan noted CxA CxB]
        (let [t {:dog_t dog_t :mid_t mid_t :chi_t chi_t :cat_t cat_t :typeLargerThan typeLargerThan
                 :noted noted :CxA CxA :CxB CxB}]
          (two-route-lattice! kb t order)
          (v/assert kb (list 'not (list 'genl chi_t mid_t)) CxA {:strength :monotonic})
          (is (= [true true true] (:answers (two-route-reading kb t)))
              "CxA reaches chi → dog over its own edge and reads the conclusion")
          (is (= (if (= :short (first order)) [true true false] [true false false])
                 (:stored (two-route-reading kb t)))))))))

(tu/deftest-kb the-mirror-licenses-a-firing-in-either-order
  ;; A symmetric predicate's stored claim states both orientations, so the mirror
  ;; orientation licenses inheritance like the stored one — through the forward entry point as
  ;; much as the backward, whichever of the claim and the symmetry arrived first.  The
  ;; firing names the symmetric declaration it was read through, so withdrawing the
  ;; symmetry withdraws exactly what only the mirror licensed.
  (doseq [sym-first? [true false]]
    (testing (if sym-first? "the symmetry arrives before the claim" "the symmetry arrives last")
      (tu/with-terms [dog_t cat_t chihuahua_t nearTo seen]
        (v/with-deferred-settle kb
          (v/assert kb (list 'genl chihuahua_t dog_t) ctx)
          (v/assert kb (list 'transitiveInArgInverse nearTo 1 'genl) ctx))
        (doseq [s (if sym-first?
                    [(list 'symmetric nearTo)
                     (list 'set/forwardRule (list 'implies (list nearTo '?x '?y) (list seen '?x '?y)))
                     (list nearTo cat_t dog_t)]
                    [(list nearTo cat_t dog_t)
                     (list 'set/forwardRule (list 'implies (list nearTo '?x '?y) (list seen '?x '?y)))
                     (list 'symmetric nearTo)])]
          (v/assert kb s ctx))
        (testing "the tuple only the mirror licenses, through both entry points"
          (is (v/ask? kb (list nearTo chihuahua_t cat_t) ctx))
          (is (holds? kb (list seen chihuahua_t cat_t)))
          (is (v/ask? kb (list seen chihuahua_t cat_t) ctx)))
        (testing "the firing names the symmetry it was read through"
          (let [reasons (into #{}
                              (comp (mapcat :because) (map :sentence))
                              (:support (tu/why-root kb (v/handle-of kb (list seen chihuahua_t cat_t)
                                                                     ctx))))]
            (is (contains? reasons (list 'symmetric nearTo)))
            (is (contains? reasons (list nearTo cat_t dog_t)))))
        (testing "withdrawing the symmetry withdraws what only the mirror licensed"
          (v/retract! kb (v/handle-of kb (list 'symmetric nearTo) ctx))
          (is (not (holds? kb (list seen chihuahua_t cat_t))))
          (is (not (v/ask? kb (list nearTo chihuahua_t cat_t) ctx)))
          (is (holds? kb (list seen cat_t dog_t)) "the stated orientation is untouched")
          (v/assert kb (list 'symmetric nearTo) ctx)
          (is (holds? kb (list seen chihuahua_t cat_t)) "and re-asserting restores it"))))))

(tu/deftest-kb a-defeated-reason-withdraws-the-firing-and-revival-restores-it
  ;; The JTMS half of `retracting-any-reason-withdraws-the-conclusion`: belief loss
  ;; without retraction.  Each reason in turn is defeated by a known-true contrary and
  ;; revived by that contrary's retraction, and the firing follows it out and back
  ;; through both entry points.
  (tu/with-terms [dog_t cat_t chihuahua_t maine_coon_t typeLargerThan outweighs]
    (v/with-deferred-settle kb
      (v/assert kb (list 'genl chihuahua_t dog_t) ctx)
      (v/assert kb (list 'genl maine_coon_t cat_t) ctx)
      (v/assert kb (list 'transitiveInArgInverse typeLargerThan 1 'genl) ctx)
      (v/assert kb (list 'transitiveInArgInverse typeLargerThan 2 'genl) ctx)
      (v/assert kb (list typeLargerThan dog_t cat_t) ctx))
    (v/assert kb (list 'implies (list typeLargerThan '?x '?y) (list outweighs '?x '?y)) ctx {:direction :forward})
    (let [goal (list outweighs chihuahua_t maine_coon_t)]
      (is (holds? kb goal))
      (doseq [reason [(list 'genl chihuahua_t dog_t)
                      (list typeLargerThan dog_t cat_t)]]
        (testing (str "defeating " (pr-str reason))
          (v/assert kb (list 'not reason) ctx {:strength :monotonic})
          (is (not (holds? kb goal)) "the defeated reason takes the firing out")
          (is (not (v/ask? kb goal ctx)))
          (v/retract! kb (v/handle-of kb (list 'not reason) ctx))
          (is (holds? kb goal) "and the revival re-derives it")
          (is (v/ask? kb goal ctx)))))))

(tu/deftest-kb an-R-fact-arriving-last-connects-and-fires
  ;; genl has the shuffled oracle and genlCx the relanding edge; this is the
  ;; declared relation's turn: the trigger index cannot connect `tangiblePartOf` to the
  ;; preserved predicate, so only the preserving re-join fires these.
  (tu/with-terms [tangiblePartOf needs_maintenance schedule Car Engine Piston]
    (v/with-deferred-settle kb
      (v/assert kb (list 'transitive tangiblePartOf) ctx)
      (v/assert kb (list 'transitiveInArgInverse needs_maintenance 1 tangiblePartOf) ctx))
    (v/assert kb (list needs_maintenance Car) ctx)
    (v/assert kb (list 'implies (list needs_maintenance '?x) (list schedule '?x)) ctx {:direction :forward})
    (is (not (holds? kb (list schedule Piston))) "nothing connects the part yet")
    (v/assert kb (list tangiblePartOf Engine Car) ctx)
    (is (holds? kb (list schedule Engine)) "one hop, connected by the late fact")
    (v/assert kb (list tangiblePartOf Piston Engine) ctx)
    (is (holds? kb (list schedule Piston)) "and the second hop extends the reach")
    (testing "withdrawing and re-asserting the transitivity round-trips the firings"
      (v/retract! kb (v/handle-of kb (list 'transitive tangiblePartOf) ctx))
      (is (not (holds? kb (list schedule Piston))))
      (v/assert kb (list 'transitive tangiblePartOf) ctx)
      (is (holds? kb (list schedule Piston))))))

(tu/deftest-kb a-batch-and-a-sequence-reach-the-same-firings-off-genl
  ;; One `with-deferred-settle` batch and the same content asserted one at a time
  ;; must land the same conclusions, for the declared relation and the lattice alike —
  ;; the batch's closing fixpoint interleaves the re-joins the sequence took one per
  ;; arrival.
  (doseq [batch? [true false]]
    (testing (if batch? "one deferred batch" "one assert at a time")
      (tu/with-terms [tangiblePartOf needs_maintenance schedule Car Engine Piston
                      appliesIn noticed TheDecree CxWide CxNarrow]
        (let [content [(list 'transitive tangiblePartOf)
                       (list 'transitiveInArgInverse needs_maintenance 1 tangiblePartOf)
                       (list tangiblePartOf Engine Car)
                       (list tangiblePartOf Piston Engine)
                       (list needs_maintenance Car)
                       (list 'set/forwardRule (list 'implies (list needs_maintenance '?x) (list schedule '?x)))
                       (list 'genlCx CxWide ctx)
                       (list 'genlCx CxNarrow CxWide)
                       (list 'transitiveInArgInverse appliesIn 2 'genlCx)
                       (list appliesIn TheDecree CxWide)
                       (list 'set/forwardRule (list 'implies (list appliesIn TheDecree '?c) (list noticed '?c)))]]
          (if batch?
            (v/with-deferred-settle kb
              (doseq [s content] (v/assert kb s ctx)))
            (doseq [s content] (v/assert kb s ctx))))
        (is (holds? kb (list schedule Piston)) "the part chain fired")
        (is (holds? kb (list schedule Engine)))
        (is (holds? kb (list noticed CxNarrow)) "and the lattice fired")
        (is (not (holds? kb (list noticed ctx))))))))

(tu/deftest-kb a-genlCx-carried-firing-descends-to-where-the-lattice-is-visible
  ;; Placement for the lattice relation: the claim in one branch, the edge in another,
  ;; and the conclusion lands only where both are visible — the context below the two.
  (tu/with-terms [appliesIn noticed TheDecree CxWide CxNarrow
                  CxLeft CxRight CxDown]
    (v/with-deferred-settle kb
      (v/assert kb (list 'genlCx CxLeft ctx) ctx)
      (v/assert kb (list 'genlCx CxRight ctx) ctx)
      (v/assert kb (list 'genlCx CxDown CxLeft) ctx)
      (v/assert kb (list 'genlCx CxDown CxRight) ctx)
      (v/assert kb (list 'genlCx CxWide ctx) ctx)
      (v/assert kb (list 'genlCx CxNarrow CxWide) ctx)
      (v/assert kb (list 'transitiveInArgInverse appliesIn 2 'genlCx) ctx))
    (v/assert kb (list appliesIn TheDecree CxWide) CxLeft)
    (v/assert kb (list 'implies (list appliesIn TheDecree '?c) (list noticed '?c))
              CxRight {:direction :forward})
    (is (seq (v/sentexes-matching kb (list noticed CxNarrow) CxDown))
        "the conclusion is homed below both branches")
    (is (empty? (v/sentexes-matching kb (list noticed CxNarrow) CxLeft))
        "and not in a branch that cannot see the rule")
    (is (v/ask? kb (list noticed CxNarrow) CxDown))))

;; ---- joining with an ordinary antecedent --------------------------------

(tu/deftest-kb an-inherited-antecedent-joins-with-a-matched-one
  ;; The other shape: the ordinary antecedent binds the variables first, so the
  ;; preserved one reaches the join closed and asks one question per binding.  The
  ;; rule goes in **first** here, so the join runs at the arriving fact's trigger
  ;; position rather than as the rule's own full pass.
  (tu/with-terms [dog_t cat_t golden_retriever_t maine_coon_t chihuahua_t siamese_t
                  typeLargerThan competing winsAgainst]
    (kinds! kb {:dog dog_t :cat cat_t :gr golden_retriever_t
                :chi chihuahua_t :mc maine_coon_t :sia siamese_t})
    (preserving! kb typeLargerThan)
    (v/assert kb (list typeLargerThan dog_t cat_t) ctx)
    (v/assert kb (list 'implies (list 'and (list competing '?x '?y) (list typeLargerThan '?x '?y))
                       (list winsAgainst '?x '?y))
              ctx {:direction :forward})
    (v/assert kb (list competing chihuahua_t maine_coon_t) ctx)
    (v/assert kb (list competing maine_coon_t chihuahua_t) ctx)
    (is (holds? kb (list winsAgainst chihuahua_t maine_coon_t)))
    (is (not (holds? kb (list winsAgainst maine_coon_t chihuahua_t)))
        "the other direction is not licensed, so the join finds nothing")))

(tu/deftest-kb a-derived-claim-licenses-the-inheritance-a-stated-one-does
  ;; A claim the fixpoint concluded is a datum like any other, so it re-joins the rules
  ;; over its predicate — or which claims inherit would depend on whether somebody
  ;; wrote them or a rule reached them.
  (tu/with-terms [dog_t cat_t golden_retriever_t maine_coon_t chihuahua_t siamese_t
                  typeLargerThan outweighs bulkierThan]
    (kinds! kb {:dog dog_t :cat cat_t :gr golden_retriever_t
                :chi chihuahua_t :mc maine_coon_t :sia siamese_t})
    (preserving! kb typeLargerThan)
    (v/assert kb (list 'implies (list bulkierThan '?x '?y) (list typeLargerThan '?x '?y)) ctx {:direction :forward})
    (v/assert kb (list 'implies (list typeLargerThan '?x '?y) (list outweighs '?x '?y)) ctx {:direction :forward})
    (v/assert kb (list bulkierThan dog_t cat_t) ctx)
    (is (holds? kb (list typeLargerThan dog_t cat_t)) "the first rule concluded the claim")
    (is (holds? kb (list outweighs chihuahua_t maine_coon_t))
        "and the second fired on what that claim licenses")))

;; ---- placement ----------------------------------------------------------

(tu/deftest-kb the-conclusion-lands-where-its-reasons-can-be-seen
  (tu/with-terms [dog_t cat_t chihuahua_t maine_coon_t typeLargerThan outweighs
                  CxUpper CxLower]
    (v/with-deferred-settle kb
      (v/assert kb (list 'genlCx CxUpper ctx) ctx)
      (v/assert kb (list 'genlCx CxLower CxUpper) ctx))
    (v/with-deferred-settle kb
      (v/assert kb (list 'asymmetric typeLargerThan) CxUpper)
      (v/assert kb (list 'transitiveInArgInverse typeLargerThan 1 'genl) CxUpper)
      (v/assert kb (list 'transitiveInArgInverse typeLargerThan 2 'genl) CxUpper)
      (v/assert kb (list typeLargerThan dog_t cat_t) CxUpper))
    ;; the edges are stated only in the lower context, so only it can see the reach
    (v/with-deferred-settle kb
      (v/assert kb (list 'genl chihuahua_t dog_t) CxLower)
      (v/assert kb (list 'genl maine_coon_t cat_t) CxLower))
    (v/assert kb (list 'implies (list typeLargerThan '?x '?y) (list outweighs '?x '?y))
              CxUpper {:direction :forward})
    (let [[sx & more] (v/sentexes-matching kb (list outweighs chihuahua_t maine_coon_t)
                                           CxLower)]
      (is (nil? more) "one placement, so reading it names no order")
      (is (some? sx) "derived, from the one context that sees the rule, the claim and both edges")
      (is (= CxLower (:context sx))
          "and it descends to the edges rather than sitting above them"))
    (is (empty? (v/sentexes-matching kb (list outweighs chihuahua_t maine_coon_t) CxUpper))
        "the context that cannot see the edges does not hold the conclusion")))

(tu/deftest-kb a-firing-with-no-common-context-is-reported-rather-than-dropped
  (tu/with-terms [dog_t cat_t chihuahua_t maine_coon_t typeLargerThan outweighs
                  CxBase CxLeft CxRight]
    (v/with-deferred-settle kb
      (v/assert kb (list 'genlCx CxBase ctx) ctx)
      (v/assert kb (list 'genlCx CxLeft CxBase) ctx)
      (v/assert kb (list 'genlCx CxRight CxBase) ctx))
    (v/with-deferred-settle kb
      (v/assert kb (list 'transitiveInArgInverse typeLargerThan 1 'genl) CxBase)
      (v/assert kb (list 'transitiveInArgInverse typeLargerThan 2 'genl) CxBase)
      (v/assert kb (list typeLargerThan dog_t cat_t) CxBase))
    ;; incomparable contexts hold one edge each: no context sees both
    (v/assert kb (list 'genl chihuahua_t dog_t) CxLeft)
    (v/assert kb (list 'genl maine_coon_t cat_t) CxRight)
    (v/assert kb (list 'implies (list typeLargerThan '?x '?y) (list outweighs '?x '?y))
              CxBase {:direction :forward})
    (is (empty? (v/sentexes-matching kb (list outweighs chihuahua_t maine_coon_t) CxLeft)))
    (is (empty? (v/sentexes-matching kb (list outweighs chihuahua_t maine_coon_t) CxRight)))
    (is (some #(and (= :no-placement (:violation %))
                    (= (list outweighs chihuahua_t maine_coon_t) (:sentence %)))
              (v/violations kb))
        "a completed firing that lands nowhere is recorded, never silently dropped")))

;; ---- a KB that declares nothing ----------------------------------------

(tu/deftest-kb no-declaration-derives-nothing-new
  (tu/with-terms [dog_t cat_t golden_retriever_t maine_coon_t chihuahua_t siamese_t
                  typeLargerThan outweighs]
    (kinds! kb {:dog dog_t :cat cat_t :gr golden_retriever_t
                :chi chihuahua_t :mc maine_coon_t :sia siamese_t})
    (v/assert kb (list typeLargerThan dog_t cat_t) ctx)
    (v/assert kb (list 'implies (list typeLargerThan '?x '?y) (list outweighs '?x '?y)) ctx {:direction :forward})
    (is (= [(list outweighs dog_t cat_t)]
           (mapv :sentence (v/sentexes-matching kb (list outweighs '?x '?y) ctx)))
        "the stored claim's own tuple and nothing else")))

;; ---- order independence -------------------------------------------------

(defn- derived-outweighs
  "The derived content and the justifications behind it, by **content** — handles are
  allocated in assertion order, which is the one thing a reordering must not move."
  [kb pred]
  (let [sentences (into #{} (map :sentence) (v/sentexes-matching kb (list pred '?x '?y) ctx))]
    {:derived sentences
     :because (into #{}
                    (map (fn [s]
                           [s (into #{}
                                    (comp (mapcat :because) (map :sentence))
                                    (:support (tu/why-root kb (v/handle-of kb s ctx))))]))
                    sentences)}))

(tu/deftest-kb the-same-content-in-any-order-reaches-the-same-firings
  ;; Every failure on this path is a *missing* answer — a firing the trigger index
  ;; could not connect — and a KB that is merely less informative than it should be
  ;; reads as correct against anything except another order of the same content.  So
  ;; the declaration, the edges, the claim and the rule are permuted together: "the
  ;; rule arrived last" is what a rule's own full join would otherwise paper over.
  (tu/with-terms [dog_t cat_t golden_retriever_t maine_coon_t chihuahua_t siamese_t
                  typeLargerThan outweighs]
    (let [content [(list 'genl chihuahua_t dog_t)
                   (list 'genl golden_retriever_t dog_t)
                   (list 'genl maine_coon_t cat_t)
                   (list 'genl siamese_t cat_t)
                   (list 'transitiveInArgInverse typeLargerThan 1 'genl)
                   (list 'transitiveInArgInverse typeLargerThan 2 'genl)
                   (list typeLargerThan dog_t cat_t)
                   (list 'set/forwardRule (list 'implies (list typeLargerThan '?x '?y) (list outweighs '?x '?y)))]
          go   (fn [order]
                 (let [k (tu/isolated-fresh)]
                   (try
                     (doseq [s order] (v/assert k s ctx))
                     (derived-outweighs k outweighs)
                     (finally (tu/clear-kb! k)))))
          rng  (java.util.Random. 20260804)
          runs (mapv (fn [_] (go (tu/shuffled rng content))) (range 8))]
      (is (= 9 (count (:derived (first runs)))) "the run is not vacuous")
      (doseq [[i r] (map-indexed vector (rest runs))]
        (is (= (first runs) r)
            (str "order " (inc i) " reached a different fixpoint:\n"
                 (pr-str (set/difference (:derived (first runs)) (:derived r)))
                 " / "
                 (pr-str (set/difference (:derived r) (:derived (first runs))))))))))

(defn- read-beside-a-contrary-claim
  "`[stored, IN, held, inherited]` for `(outweighs chihuahua maine_coon)` at CxA after the
  writes `ops`, in order, beside `kinds!` and `preserving!` in CxUniverse: whether the
  firing is stored, believed (`v/believed?`), matched, and whether `ask?` answers the inherited
  claim it joins on.

  ```
  CxA  G = (typicallyLargerThan dog cat) M                                    (:claim)
       (typicallyLargerThan ?x ?y) => (outweighs ?x ?y)                       (:rule)
       S = (typicallyLargerThan maine_coon chihuahua), at `strength`          (:specific)
       (not S) M, which places the defeat of S in CxA                         (:denial)
  ```"
  [strength ops]
  (tu/with-neutral-kb [kb tu/fresh]
    (tu/with-terms [dog_t cat_t golden_retriever_t maine_coon_t chihuahua_t siamese_t
                    typicallyLargerThan outweighs CxA]
      (v/assert kb (list 'genlCx CxA ctx) ctx)
      (kinds! kb {:dog dog_t :cat cat_t :gr golden_retriever_t
                  :chi chihuahua_t :mc maine_coon_t :sia siamese_t})
      (preserving! kb typicallyLargerThan)
      (let [specific (list typicallyLargerThan maine_coon_t chihuahua_t)
            target   (list outweighs chihuahua_t maine_coon_t)]
        (doseq [op ops]
          (case op
            :claim    (v/assert kb (list typicallyLargerThan dog_t cat_t) CxA {:strength :monotonic})
            :rule     (v/assert kb (list 'set/forwardRule (list 'implies (list typicallyLargerThan '?x '?y)
                                                                (list outweighs '?x '?y)))
                                CxA {:strength :monotonic})
            :specific (v/assert kb specific CxA {:strength strength})
            :denial   (v/assert kb (list 'not specific) CxA {:strength :monotonic})))
        (let [h (v/handle-of kb target CxA)]
          [(some? h)
           (boolean (some->> h (v/believed? kb)))
           (boolean (seq (v/sentexes-matching kb target CxA)))
           (v/ask? kb (list typicallyLargerThan chihuahua_t maine_coon_t) CxA)])))))

(tu/deftest-kb a-defeated-contrary-claim-gives-the-inherited-firing-back-in-every-order
  ;; S is `:default`, so the firing is stored with a defeat resting on S.  The
  ;; denial's defeat hides S at CxA, so the firing is believed there, as `ask?`
  ;; reads the inherited claim it joins on.
  (is (= #{[true true true true]}
         (into #{} (map #(read-beside-a-contrary-claim :default %))
               (for [a [:claim :rule :specific :denial] b [:claim :rule :specific :denial]
                     c [:claim :rule :specific :denial] d [:claim :rule :specific :denial]
                     :when (= 4 (count (distinct [a b c d])))]
                 [a b c d])))))

(tu/deftest-kb a-contrary-claim-stores-the-inherited-firing-hidden-at-either-strength
  (is (= {:default #{[true false false false]} :monotonic #{[true false false false]}}
         (into {} (for [st [:default :monotonic]]
                    [st (into #{} (map #(read-beside-a-contrary-claim st %))
                              (for [a [:claim :rule :specific] b [:claim :rule :specific]
                                    c [:claim :rule :specific]
                                    :when (= 3 (count (distinct [a b c])))]
                                [a b c]))])))))

(tu/deftest-kb an-inherited-firing-stays-default-while-an-exceptWhen-on-its-rule-comes-and-goes
  (tu/with-terms [down_kind noted blocked lower_t upper_t]
    (let [rule    (list 'implies (list down_kind '?x) (list noted '?x))
          classes (fn [] (into {} (for [t [lower_t upper_t]]
                                    [t (into #{} (map :strength)
                                             (v/supporting-justifications
                                              kb (v/handle-of kb (list noted t) ctx)))])))
          exc     #(list 'exceptWhen (list blocked '?x) (list 'sentexHandle (v/handle-of kb rule ctx)))]
      (doseq [s [(list 'transitiveInArgInverse down_kind 1 'genl) (list 'genl lower_t upper_t)
                 (list down_kind upper_t)]]
        (v/assert kb s ctx {:strength :monotonic}))
      (v/assert kb rule ctx {:strength :monotonic :direction :forward})
      (let [before (classes)
            during (do (v/assert kb (exc) ctx {:strength :monotonic}) (classes))
            after  (do (v/retract! kb (v/handle-of kb (exc) ctx)) (classes))]
        (is (= [{lower_t #{:default} upper_t #{:monotonic}}
                {lower_t #{:default} upper_t #{:default}}
                {lower_t #{:default} upper_t #{:monotonic}}
                {lower_t #{:default} upper_t #{:monotonic}}]
               [before during after (do (v/recover kb) (classes))]))))))

(defn- read-beside-a-separated-membership
  "`[stored, IN, held, inherited]` for `(noted lower)` in CxUniverse after the writes `ops`,
  in order, as `read-beside-a-contrary-claim` reads its firing: whether the firing is
  stored, believed, matched, and whether `ask?` answers the inherited `(down_kind lower)` it
  joins on.  The declaration and `(genl lower upper)` are written first at `decl`.

  ```
  (down_kind upper), at `claim`                                (:claim)
  (down_kind ?x) => (noted ?x)                                 (:rule)
  (disjoint down_kind plain_kind) M                            (:sep)
  (plain_kind lower), at `member`                              (:member)
  ```"
  [{:keys [decl claim member]} ops]
  (tu/with-neutral-kb [kb tu/fresh]
    (tu/with-terms [down_kind plain_kind upper lower noted]
      (v/assert kb (list 'transitiveInArgInverse down_kind 1 'genl) ctx {:strength decl})
      (v/assert kb (list 'genl lower upper) ctx {:strength decl})
      (doseq [op ops]
        (case op
          :claim  (v/assert kb (list down_kind upper) ctx {:strength claim})
          :rule   (v/assert kb (list 'set/forwardRule (list 'implies (list down_kind '?x)
                                                            (list noted '?x)))
                            ctx {:strength :monotonic})
          :sep    (v/assert kb (list 'disjoint down_kind plain_kind) ctx {:strength :monotonic})
          :member (v/assert kb (list plain_kind lower) ctx {:strength member})))
      (let [target (list noted lower)
            h      (v/handle-of kb target ctx)]
        [(some? h)
         (boolean (some->> h (v/believed? kb)))
         (boolean (seq (v/sentexes-matching kb target ctx)))
         (v/ask? kb (list down_kind lower) ctx)]))))

(tu/deftest-kb each-re-join-channel-fires-what-its-arrival-licenses
  ;; a declaration is refused before its relation's `transitive`, hence that case's retract
  (tu/with-terms [down_kind plain_kind upper_t lower_t noted at_noted seed_kind
                  tangiblePartOf Car Engine Seed]
    (let [rule   (list 'set/forwardRule (list 'implies (list down_kind '?x) (list noted '?x)))
          along  #(list 'transitiveInArgInverse down_kind 1 %)
          cases  {:claim       [[(along 'genl) (list 'genl lower_t upper_t) rule]
                                (list down_kind upper_t) (list noted lower_t)]
                  :reach       [[(list 'transitive tangiblePartOf) (along tangiblePartOf)
                                 (list down_kind Car) rule]
                                (list tangiblePartOf Engine Car) (list noted Engine)]
                  :declaration [[(list 'genl lower_t upper_t) (list down_kind upper_t) rule]
                                (along 'genl) (list noted lower_t)]
                  :transitive  [[(list 'transitive tangiblePartOf) (along tangiblePartOf)
                                 {:retract (list 'transitive tangiblePartOf)}
                                 (list tangiblePartOf Engine Car) (list down_kind Car) rule]
                                (list 'transitive tangiblePartOf) (list noted Engine)]}
          shipped @#'inherit/rejoin-channels
          fired? (fn [[before arrival target] channels]
                   (let [k (tu/isolated-fresh)]
                     (try
                       (with-redefs [inherit/rejoin-channels channels]
                         (doseq [s before]
                           (if-let [gone (and (map? s) (:retract s))]
                             (v/retract! k (v/handle-of k gone ctx))
                             (v/assert k s ctx)))
                         (v/assert k arrival ctx)
                         (holds? k target))
                       (finally (tu/clear-kb! k)))))]
      (is (= (set (keys cases)) shipped) "a case for each channel the re-join reads")
      (doseq [[channel c] (sort cases)]
        (is (= [true false] [(fired? c shipped) (fired? c (disj shipped channel))])
            (str channel)))
      (testing "a claim moves every goal its reach meets"
        (v/assert kb (along 'genl) ctx)
        (v/assert kb (list 'genl lower_t upper_t) ctx)
        (v/assert kb (list seed_kind Seed) ctx)
        (doseq [t [lower_t upper_t]]
          (v/assert kb (list 'set/forwardRule
                             (list 'implies (list 'and (list down_kind t) (list seed_kind '?y))
                                   (list at_noted t)))
                    ctx))
        (v/assert kb rule ctx)
        (v/assert kb (list down_kind upper_t) ctx)
        (is (= [true true true true]
               (mapv #(holds? kb %) [(list noted lower_t) (list noted upper_t)
                                     (list at_noted lower_t) (list at_noted upper_t)]))))
      (testing "a datum that moves denials alone is re-checked and re-joins no rule"
        (v/assert kb (list 'disjoint down_kind plain_kind) ctx {:strength :monotonic})
        (doseq [s [(list plain_kind lower_t) (list 'not (list down_kind upper_t))]]
          (is (= [nil true] [(inherit/rejoin-rules kb s) (boolean (seq (inherit/recheck-rules kb s)))])
              (str s)))))))

(tu/deftest-kb a-separated-membership-denies-an-inherited-antecedent-in-every-order
  ;; `(plain lower)` denies `(down lower)`: no term is a member of two disjoint types.
  ;; Beside a `:default` reading the firing is made, with a defeat resting on the
  ;; membership of either strength.  A reading known-true throughout defeats a
  ;; `:default` membership instead (the inherited nogood), and the firing stands.
  (let [orders (for [a [:claim :rule :sep :member] b [:claim :rule :sep :member]
                     c [:claim :rule :sep :member] d [:claim :rule :sep :member]
                     :when (= 4 (count (distinct [a b c d])))]
                 [a b c d])]
    (is (= {:default-member   #{[true false false false]}
            :monotonic-member #{[true false false false]}
            :known-true       #{[true true true true]}}
           (into {}
                 (for [[k strengths] {:default-member   {:decl :default :claim :default
                                                         :member :default}
                                      :monotonic-member {:decl :default :claim :default
                                                         :member :monotonic}
                                      :known-true       {:decl :monotonic :claim :monotonic
                                                         :member :default}}]
                   [k (into #{} (map #(read-beside-a-separated-membership strengths %))
                            orders)]))))))

(def ^:private reader-cases
  "`[name writes after believed]`: the `writes` in any order, then `after` in this one,
  and the readers that believe `(noted lower_t)`.  `U` is CxUniverse, `C` and `S` are
  siblings below it and `D` is below both.  A write is `[sentence context strength]`,
  `[:retract sentence context]` or `[:except sentence context at]`."
  '[[:monotonic-member [top rule sep [(plain_kind lower_t) U :monotonic]] [] #{}]
    [:member-retracted [top rule sep [(plain_kind lower_t) U :monotonic]]
     [[:retract (plain_kind lower_t) U]] #{U C S D}]
    [:member-excepted [top rule sep [(plain_kind lower_t) U :monotonic]]
     [[:except (plain_kind lower_t) U U]] #{U C S D}]
    [:member-excepted-below [top rule sep [(plain_kind lower_t) U :monotonic]]
     [[:except (plain_kind lower_t) U C]] #{C D}]
    [:member-below [top rule sep [(plain_kind lower_t) C :monotonic]] [] #{U S}]
    [:default-member-below [top rule sep [(plain_kind lower_t) C :default]] [] #{U S}]
    [:default-member-in-a-sibling [top rule sep [(plain_kind lower_t) S :default]] [] #{U C}]
    [:denial-excepted [top rule [(not (down_kind top_t)) U :monotonic]]
     [[:except (not (down_kind top_t)) U U]] #{U C S D}]
    [:denial-excepted-below [top rule [(not (down_kind top_t)) U :monotonic]]
     [[:except (not (down_kind top_t)) U C]] #{C D}]
    [:denial-below [top rule [(not (down_kind top_t)) C :monotonic]] [] #{U S}]
    [:rule-below-a-denial-beside-it
     [top [(set/forwardRule (implies (down_kind ?x) (noted ?x))) C :monotonic]
      [(not (down_kind top_t)) S :monotonic]]
     [] #{C}]
    [:displacer-defeated-below
     [top rule [(not (down_kind upper_t)) U :default] [(down_kind middle_t) U :default]]
     [[(not (down_kind middle_t)) C :monotonic]] #{U S}]
    [:exception-below [top rule mark [(plain_kind lower_t) U :monotonic]]
     [[(siblingDisjointException down_kind plain_kind) C :monotonic]] #{C D}]
    [:default-exception-below [top rule mark [(plain_kind lower_t) U :default]]
     [[(siblingDisjointException down_kind plain_kind) C :default]] #{C D}]
    [:exception-below-a-member-below [top rule mark [(plain_kind lower_t) C :monotonic]]
     [[(siblingDisjointException down_kind plain_kind) D :monotonic]] #{U S D}]
    [:exception-excepted-below
     [top rule mark [(plain_kind lower_t) U :monotonic]
      [(siblingDisjointException down_kind plain_kind) U :monotonic]]
     [[:except (siblingDisjointException down_kind plain_kind) U C]] #{U S}]
    [:exception-defeated-below
     [top rule mark [(plain_kind lower_t) U :monotonic]
      [(siblingDisjointException down_kind plain_kind) U :default]]
     [[(not (siblingDisjointException down_kind plain_kind)) C :monotonic]] #{U S}]
    [:exception-retracted
     [top rule mark [(plain_kind lower_t) U :monotonic]
      [(siblingDisjointException down_kind plain_kind) C :monotonic]]
     [[:retract (siblingDisjointException down_kind plain_kind) C]] #{}]
    [:monotonic-claim-beside-a-monotonic-denial
     [[(down_kind top_t) U :monotonic] rule [(not (down_kind upper_t)) U :monotonic]] [] #{}]
    [:monotonic-claim-beside-a-monotonic-denial-below
     [[(down_kind top_t) U :monotonic] rule [(not (down_kind upper_t)) C :monotonic]] [] #{U S}]
    [:own-tuple-stated-after-its-firing [top rule [(not (down_kind lower_t)) U :monotonic]]
     [[(down_kind lower_t) U :default]] #{}]
    [:own-tuple-stated-then-excepted-below [top rule [(down_kind lower_t) U :default]]
     [[:except (down_kind lower_t) U C]] #{U C S D}]
    [:generated-rule-beside-a-denial
     [[(seed_kind Seed) U :default]
      [(implies (down_kind ?x) (implies (seed_kind ?y) (noted ?x))) U :monotonic]
      [(not (down_kind upper_t)) U :monotonic] top] [] #{}]
    [:claim-excepted-beside-a-second-below-a-denial
     [top [(down_kind top_t) S :default] [(not (down_kind upper_t)) S :monotonic] rule]
     [[:except (down_kind top_t) U S]] #{U C}]
    [:separating-edge-arriving-last
     [top rule mark [(plain_kind lower_t) U :monotonic] [:retract (genl plain_kind kind_root) U]]
     [[(genl plain_kind kind_root) U :monotonic]] #{}]
    [:context-edge-showing-a-contrary-last
     [[(down_kind top_t) C :default] [(set/forwardRule (implies (down_kind ?x) (noted ?x))) C :monotonic]
      [(not (down_kind upper_t)) S :monotonic] [:retract (genlCx D S) U]]
     [[(genlCx D S) U :monotonic]] #{C}]
    [:context-edge-showing-a-firing-last
     [[(down_kind top_t) S :default] [(set/forwardRule (implies (down_kind ?x) (noted ?x))) S :monotonic]
      [(not (down_kind upper_t)) C :monotonic] [:retract (genlCx D S) U]]
     [[(genlCx D S) U :monotonic]] #{S}]])

(defn- readers-believing
  "The readers that believe `(noted lower_t)` once `writes` and `after` are written over
  the world `reader-cases` assumes, and again after a `recover` where `recover?`, with
  `batch?` deciding whether `writes` share one settle."
  [writes after batch? recover?]
  (tu/with-terms [down_kind plain_kind kind_root noted lower_t middle_t upper_t top_t
                  seed_kind Seed CxChild CxSibling CxBoth]
    (let [names {'down_kind down_kind 'plain_kind plain_kind 'kind_root kind_root
                 'noted noted 'lower_t lower_t 'middle_t middle_t 'upper_t upper_t 'top_t top_t
                 'seed_kind seed_kind 'Seed Seed 'U ctx 'C CxChild 'S CxSibling 'D CxBoth}
          named {'top  '[(down_kind top_t) U :default]
                 'rule '[(set/forwardRule (implies (down_kind ?x) (noted ?x))) U :monotonic]
                 'sep  '[(disjoint down_kind plain_kind) U :monotonic]
                 'mark '[(sibling_disjoint kind_root) U :monotonic]}
          k     (tu/isolated-fresh)
          write (fn [op]
                  (let [[a b c d] (walk/postwalk-replace names (get named op op))]
                    (case a
                      :retract (v/retract! k (v/handle-of k b c))
                      :except  (v/assert k (list 'except (list 'sentexHandle (v/handle-of k b c)))
                                         d {:strength :monotonic})
                      (v/assert k a b {:strength c}))))
          reads #(into #{}
                       (keep (fn [r]
                               (when (v/ask? k (list noted lower_t) (names r)) r)))
                       '[U C S D])]
      (try
        (run! write '[[(transitiveInArgInverse down_kind 1 genl) U :monotonic]
                      [(genl lower_t middle_t) U :monotonic]
                      [(genl middle_t upper_t) U :monotonic]
                      [(genl upper_t top_t) U :monotonic]
                      [(genl down_kind kind_root) U :monotonic]
                      [(genl plain_kind kind_root) U :monotonic]
                      [(genlCx C U) U :monotonic] [(genlCx S U) U :monotonic]
                      [(genlCx D C) U :monotonic] [(genlCx D S) U :monotonic]])
        (if batch?
          (v/with-deferred-settle k (run! write writes))
          (run! write writes))
        (run! write after)
        (let [live (reads)]
          (if recover?
            (do (v/recover k) [live (reads)])
            [live]))
        (finally (tu/clear-kb! k))))))

(defn- believing-by-case
  "Each of `reader-cases` over `(runs writes)`, `[order batch? recover?]` rows, as its name to
  the readings they gave."
  [runs]
  (into {} (for [[nm writes after] reader-cases]
             [nm (into #{} cat (for [[order batch? recover?] (runs writes)]
                                 (readers-believing order after batch? recover?)))])))

(tu/deftest-kb an-inherited-firing-is-believed-by-the-readers-no-contrary-reaches
  (is (= (into {} (map (fn [[nm _ _ believed]] [nm #{believed}])) reader-cases)
         (believing-by-case (fn [ws] [[(reverse ws) false true]])))))

(tu/deftest-kb a-genlCx-edge-past-the-contrary-limit-re-places-the-firings-placed-across
  (with-redefs-fn {#'vaelii.impl.special/contrary-limit 0}
    #(doseq [[nm writes after believed] reader-cases
             :when (#{:context-edge-showing-a-contrary-last :context-edge-showing-a-firing-last} nm)]
       (is (= [believed] (readers-believing writes after false false)) (name nm)))))

(tu/deftest-kb ^:slow an-inherited-firing-is-believed-by-the-readers-no-contrary-reaches-in-every-order
  (is (= (into {} (map (fn [[nm _ _ believed]] [nm #{believed}])) reader-cases)
         (believing-by-case #(for [o (tu/permutations %) batch? [false true]] [o batch? true])))))

(defn- covered-scenario
  "Build the preserved predicate and one rule over it, and return `:claim1`, `:claim2`,
  their contexts `:claim1-ctx` and `:claim2-ctx`, and `:observe`.  `claim1` licenses the
  goal `(rel far mid)` at both preserved positions; `claim2` licenses it at position 2
  alone and covers the reading `claim1` gives once both are stored.  `observe` reads the
  conclusion `(seen far mid)` in `CxRight` as `[handle verdicts believed?]`."
  [kb]
  (tu/with-terms [rel side top far mid seen CxBase CxRight CxJoin]
    (let [claim1  (list rel side top)
          claim2  (list rel far top)
          rule    (list 'implies (list rel '?x '?y) (list seen '?x '?y))
          observe (fn []
                    (let [h (v/handle-of kb (list seen far mid) CxRight)]
                      [h (when h (v/justification-verdicts kb h CxRight))
                       (boolean (and h (v/believed? kb h)))]))]
      (doseq [[sub sup] [[CxRight CxBase] [CxJoin CxBase] [CxJoin CxRight]]]
        (v/assert kb (list 'genlCx sub sup) ctx {:strength :monotonic}))
      (v/assert kb (list 'genl far side) CxBase)
      (v/assert kb (list 'genl mid top) CxRight)
      (v/assert kb (list 'transitiveInArgInverse rel 1 'genl) CxBase)
      (v/assert kb (list 'transitiveInArgInverse rel 2 'genl) CxBase)
      (v/assert kb rule CxBase {:direction :forward})
      {:claim1 claim1 :claim2 claim2 :claim1-ctx CxBase :claim2-ctx CxRight
       :observe observe})))

(defn- covered-witness
  "Build the preserved predicate and one rule over it, assert the two claims in the order
  `claim2-first?` gives, and return `[first second retracted]`: for the conclusion
  `(seen far mid)` in `CxRight` after each step, `[handle verdicts believed?]`.
  `claim1` licenses the goal at both preserved positions; `claim2` licenses it at position
  2 alone and covers the reading `claim1` gives once both are stored.  `settle-path?`
  asserts the second claim in a `with-deferred-settle` batch, so the closing settle's
  pass drops the covered firing (`settle/apply-pass!`)."
  ([kb claim2-first?] (covered-witness kb claim2-first? false))
  ([kb claim2-first? settle-path?]
   (let [{:keys [claim1 claim2 claim1-ctx claim2-ctx observe]} (covered-scenario kb)
         first-claim  (if claim2-first? claim2 claim1)
         first-ctx    (if claim2-first? claim2-ctx claim1-ctx)
         second-claim (if claim2-first? claim1 claim2)
         second-ctx   (if claim2-first? claim1-ctx claim2-ctx)]
     (v/assert kb first-claim first-ctx)
     (let [first (observe)]
       (if settle-path?
         (v/with-deferred-settle kb (v/assert kb second-claim second-ctx))
         (v/assert kb second-claim second-ctx))
       (let [second (observe)]
         (v/retract! kb (v/handle-of kb claim2 claim2-ctx))
         [first second (observe)])))))

(defn- is-covered-witness-dropped
  "Assert the three observations `covered-witness` returns.  The first has one support.
  The second has one support, the covering reading's firing; the firing over the covered
  reading is gone, not blocked.  The third has one support again after `claim2`, the
  selected claim, is retracted."
  [[[_ v1 b1] [_ v2 b2] [_ v3 b3]]]
  (is b1 "the first claim derives the conclusion")
  (is (= 1 (count v1)))
  (is (= 1 (count (filter #{:supports} (vals v1)))))
  (is b2 "the second claim keeps the conclusion believed")
  (is (= 1 (count v2)) "the firing over the covered reading is dropped")
  (is (= 1 (count (filter #{:supports} (vals v2)))))
  (is (not-any? #{:blocked} (vals v2)))
  (is b3 "retracting the selected claim revives the covered reading")
  (is (= 1 (count v3)))
  (is (= 1 (count (filter #{:supports} (vals v3)))))
  (is (not-any? #{:blocked} (vals v3))))

(tu/deftest-kb a-firing-over-an-inherited-reading-a-later-claim-covers-is-dropped
  (is-covered-witness-dropped (covered-witness kb false)))

(tu/deftest-kb a-firing-over-an-inherited-reading-a-later-claim-covers-is-dropped-in-the-reverse-order
  (is-covered-witness-dropped (covered-witness kb true)))

(tu/deftest-kb a-covered-firing-is-dropped-in-the-closing-settle-of-a-batch
  (is-covered-witness-dropped (covered-witness kb false true))
  (is-covered-witness-dropped (covered-witness kb true true)))

(tu/deftest-kb a-covered-firing-stored-before-recover-is-dropped-by-recover
  (doseq [claim2-first? [false true]]
    (let [{:keys [claim1 claim2 claim1-ctx claim2-ctx observe]} (covered-scenario kb)
          first-claim  (if claim2-first? claim2 claim1)
          first-ctx    (if claim2-first? claim2-ctx claim1-ctx)
          second-claim (if claim2-first? claim1 claim2)
          second-ctx   (if claim2-first? claim1-ctx claim2-ctx)]
      (binding [chain/*drop-covered?* false
                chain/*drop-preserving-witnesses?* false]
        (v/assert kb first-claim first-ctx)
        (v/assert kb second-claim second-ctx))
      (when-not claim2-first?
        (is (= 2 (count (second (observe))))
            "the firing over the covered reading is stored before recovery"))
      (reset! (reasoning/owed-drops kb) #{})
      (v/recover kb)
      (let [[_ v2 b2] (observe)]
        (is b2 "recover keeps the conclusion believed")
        (is (= 1 (count v2)) "recover drops the firing over the covered reading")
        (is (= 1 (count (filter #{:supports} (vals v2)))))
        (is (not-any? #{:blocked} (vals v2))))
      (v/retract! kb (v/handle-of kb claim2 claim2-ctx))
      (let [[_ v3 b3] (observe)]
        (is b3 "retracting the selected claim revives the covered reading")
        (is (= 1 (count v3)))
        (is (= 1 (count (filter #{:supports} (vals v3)))))))))

(tu/deftest-kb the-covered-firings-drop-in-content-order-in-either-arrival-order
  (doseq [first-rule [:a :z]]
    (tu/with-terms [rel side top far mid aseen zseen CxBase CxRight CxJoin]
      (let [claim1 (list rel side top)
            claim2 (list rel far top)
            rules  {:a (list 'implies (list rel '?x '?y) (list aseen '?x '?y))
                    :z (list 'implies (list rel '?x '?y) (list zseen '?x '?y))}
            rh     (atom {})]
        (doseq [[sub sup] [[CxRight CxBase] [CxJoin CxBase] [CxJoin CxRight]]]
          (v/assert kb (list 'genlCx sub sup) ctx {:strength :monotonic}))
        (v/assert kb (list 'genl far side) CxBase)
        (v/assert kb (list 'genl mid top) CxRight)
        (v/assert kb (list 'transitiveInArgInverse rel 1 'genl) CxBase)
        (v/assert kb (list 'transitiveInArgInverse rel 2 'genl) CxBase)
        (let [[first-rule second-rule] (if (= :a first-rule) [:a :z] [:z :a])]
          (swap! rh assoc first-rule
                 (v/assert kb (rules first-rule) CxBase {:direction :forward}))
          (v/assert kb claim1 CxBase)
          (swap! rh assoc second-rule
                 (v/assert kb (rules second-rule) CxBase {:direction :forward})))
        (let [seen  (atom [])
              drops (atom [])
              stale chain/stale-preserving-firings
              drop  jtms/drop-justification!]
          (with-redefs [chain/stale-preserving-firings
                        (fn [k jids]
                          (let [r (stale k jids)]
                            (when (seq r)
                              (swap! seen conj
                                     (mapv #(-> (p/get-justification (:records k) %) :informant)
                                           r)))
                            r))
                        jtms/drop-justification!
                        (fn [tms jid]
                          (swap! drops conj (:informant (jtms/justification tms jid)))
                          (drop tms jid))]
            (v/assert kb claim2 CxRight))
          (let [a (:a @rh) z (:z @rh)]
            (is (seq @seen))
            (is (every? #(= [a z] %) @seen)
                "the stale firings are answered in content order, not handle order")
            (is (= [a z] (filterv #{a z} @drops))
                "and dropped in that order")))))))

(tu/deftest-kb a-covered-firing-is-kept-when-the-same-settle-blocks-the-covering-claim
  (tu/with-terms [rel side top far mid seen coverBase pair w1 w2 CxBase CxRight CxJoin]
    (let [claim1  (list rel side top)
          rule    (list 'implies (list rel '?x '?y) (list seen '?x '?y))
          cover   (list 'implies (list 'and (list coverBase '?x '?y)
                                       (list pair '?u '?v)
                                       (list 'different '?u '?v))
                        (list rel '?x '?y))
          observe (fn []
                    (let [h (v/handle-of kb (list seen far mid) CxRight)]
                      [h (when h (v/justification-verdicts kb h CxRight))
                       (boolean (and h (v/believed? kb h)))]))]
      (doseq [[sub sup] [[CxRight CxBase] [CxJoin CxBase] [CxJoin CxRight]]]
        (v/assert kb (list 'genlCx sub sup) ctx {:strength :monotonic}))
      (v/assert kb (list 'genl far side) CxBase)
      (v/assert kb (list 'genl mid top) CxRight)
      (v/assert kb (list 'transitiveInArgInverse rel 1 'genl) CxBase)
      (v/assert kb (list 'transitiveInArgInverse rel 2 'genl) CxBase)
      (v/assert kb rule CxBase {:direction :forward})
      (v/assert kb claim1 CxBase)
      (v/assert kb cover CxRight {:direction :forward})
      (v/assert kb (list pair w1 w2) CxRight)
      (v/with-deferred-settle kb
        (v/assert kb (list coverBase far top) CxRight)
        (v/assert kb (list 'sameAs w1 w2) CxRight))
      (let [[_ v b] (observe)]
        (is b "the covered reading keeps the conclusion believed")
        (is (= 1 (count v)))
        (is (= 1 (count (filter #{:supports} (vals v)))))
        (is (not-any? #{:blocked} (vals v)))))))

(tu/deftest-kb a-covered-firing-survives-an-interrupted-edit-that-adds-the-covering-claim
  (let [{:keys [claim1 claim2 claim1-ctx claim2-ctx observe]} (covered-scenario kb)
        h-dummy (v/assert kb (list (tu/tmp-pred "removable") (tu/tmp-ind "Removable")) ctx)]
    (v/assert kb claim1 claim1-ctx)
    (let [[h0 v0] (observe)]
      (is (true? (and h0 (v/believed? kb h0))))
      (is (= 1 (count v0)))
      (with-redefs [chain/check-stop!
                    (fn [] (throw (ex-info "the edit stopped after its suspension settle"
                                           {:type :interrupted :bound :stop?})))]
        (is (thrown? clojure.lang.ExceptionInfo
                     (v/edit! kb {:add [[claim2 claim2-ctx]] :remove [h-dummy]}
                              {:max-ms 100000}))))
      (is (nil? (v/handle-of kb claim2 claim2-ctx)) "the edit's add is rolled back")
      (let [[h v b] (observe)]
        (is b "the covered firing keeps the conclusion believed after the rollback")
        (is (= h0 h) "at the handle it had before the edit")
        (is (= 1 (count v)))
        (is (= 1 (count (filter #{:supports} (vals v)))))))))

(tu/deftest-kb an-owed-preserving-drop-is-rechecked-after-the-draining-settles-sweep
  (tu/with-terms [rel side top far mid seen coverBase pair w1 w2 CxBase CxRight CxJoin]
    (let [claim1  (list rel side top)
          rule    (list 'implies (list rel '?x '?y) (list seen '?x '?y))
          cover   (list 'implies (list 'and (list coverBase '?x '?y)
                                       (list pair '?u '?v)
                                       (list 'different '?u '?v))
                        (list rel '?x '?y))
          observe (fn []
                    (let [h (v/handle-of kb (list seen far mid) CxRight)]
                      [h (when h (v/justification-verdicts kb h CxRight))
                       (boolean (and h (v/believed? kb h)))]))]
      (doseq [[sub sup] [[CxRight CxBase] [CxJoin CxBase] [CxJoin CxRight]]]
        (v/assert kb (list 'genlCx sub sup) ctx {:strength :monotonic}))
      (v/assert kb (list 'genl far side) CxBase)
      (v/assert kb (list 'genl mid top) CxRight)
      (v/assert kb (list 'transitiveInArgInverse rel 1 'genl) CxBase)
      (v/assert kb (list 'transitiveInArgInverse rel 2 'genl) CxBase)
      (v/assert kb rule CxBase {:direction :forward})
      (v/assert kb claim1 CxBase)
      (v/assert kb cover CxRight {:direction :forward})
      (v/assert kb (list pair w1 w2) CxRight)
      (binding [chain/*drop-covered?* false
                chain/*drop-preserving-witnesses?* false]
        (v/assert kb (list coverBase far top) CxRight))
      (is (= 2 (count (second (observe)))) "the covering claim covers the first reading")
      (is (seq (chain/owed-preserving-drops kb)) "the covered firing is owed a drop")
      (let [[h0 v0] (observe)
            claim1-h (v/handle-of kb claim1 CxBase)
            covered (set (keep (fn [[jid verdict]]
                                 (when (and (= :supports verdict)
                                            (some #{claim1-h}
                                                  (:antecedents (p/get-justification
                                                                 (:records kb) jid))))
                                   jid))
                               v0))]
        (is (= 1 (count covered)))
        (v/with-deferred-settle kb
          (v/assert kb (list 'sameAs w1 w2) CxRight))
        (let [[h v b] (observe)]
          (is b "the covered reading keeps the conclusion believed")
          (is (= h0 h) "at the handle it had before the drain")
          (is (= 1 (count v)))
          (is (= 1 (count (filter #{:supports} (vals v)))))
          (is (every? #(contains? (set (keys v)) %) covered)
              "and the covered firing itself, not a re-derivation")
          (is (not-any? #{:blocked} (vals v))))))))

(tu/deftest-kb a-reading-tie-orders-by-the-readings-content
  (tu/with-terms [rel side top far mid seen CxBase CxRight CxJoin]
    (let [claim1 (list rel side top)
          rule   (list 'implies (list rel '?x '?y) (list seen '?x '?y))]
      (doseq [[sub sup] [[CxRight CxBase] [CxJoin CxBase] [CxJoin CxRight]]]
        (v/assert kb (list 'genlCx sub sup) ctx {:strength :monotonic}))
      (v/assert kb (list 'genl far side) CxBase)
      (v/assert kb (list 'genl mid top) CxRight)
      (v/assert kb (list 'transitiveInArgInverse rel 1 'genl) CxBase)
      (v/assert kb (list 'transitiveInArgInverse rel 2 'genl) CxBase)
      (let [rh (v/assert kb rule CxBase {:direction :forward})]
        (v/assert kb claim1 CxBase)
        (let [h  (v/handle-of kb (list seen far mid) CxRight)
              recs (:records kb)
              tms  (reasoning/tms kb)
              j0   (first (filter #(= rh (:informant (jtms/justification tms %)))
                                  (jtms/supports tms h)))
              base (p/get-justification recs j0)
              h-zz (v/assert kb (list (tu/tmp-pred "zzz") far) CxRight)
              h-aa (v/assert kb (list (tu/tmp-pred "aaa") far) CxRight)
              mk   (fn [reading]
                     (let [id (p/next-id recs)
                           j  (jtms/->just id (:informant base) (:antecedents base)
                                           (:consequence base) (:bindings base)
                                           (:strength base) (:subsumptions base) reading)]
                       (p/put-justification recs j)
                       (jtms/add-justification tms j)
                       id))
              r-zz (mk {:readers #{CxBase}
                        :rewrite-reads #{{:goal (list 'rewriteOf far top)
                                          :handle h-zz :outputs {}}}})
              r-aa (mk {:readers #{CxBase}
                        :rewrite-reads #{{:goal (list 'rewriteOf far top)
                                          :handle h-aa :outputs {}}}})]
          (is (< h-zz h-aa) "the later-content sentex has the lower handle")
          (binding [chain/*drop-covered?* false
                    chain/*drop-preserving-witnesses?* false]
            (v/assert kb (list rel far top) CxRight))
          (is (= [r-aa r-zz] (chain/stale-preserving-firings kb [r-zz r-aa]))
              "the tied firings order by the content of their readings")
          (let [dropped (atom [])
                drop    jtms/drop-justification!]
            (with-redefs [jtms/drop-justification!
                          (fn [tms jid] (swap! dropped conj jid) (drop tms jid))]
              (chain/drop-stale-preserving-firings! kb [r-zz r-aa]))
            (is (= [r-aa r-zz] @dropped) "and drop in that order")))))))

(tu/deftest-kb a-preview-rollback-keeps-a-covered-firing-the-baseline-held
  (let [{:keys [claim1 claim2 claim1-ctx claim2-ctx observe]} (covered-scenario kb)]
    (binding [chain/*drop-covered?* false
              chain/*drop-preserving-witnesses?* false]
      (v/assert kb claim1 claim1-ctx)
      (v/assert kb claim2 claim2-ctx))
    (reset! (reasoning/owed-drops kb) #{})
    (let [[h0 v0] (observe)]
      (is (= 2 (count v0)) "the baseline holds both firings")
      (v/preview kb {:remove [(v/handle-of kb claim1 claim1-ctx)]})
      (let [[h v b] (observe)]
        (is b "the conclusion stays believed")
        (is (= h0 h) "the conclusion keeps its handle")
        (is (= (set (keys v0)) (set (keys v)))
            "the rollback keeps both firings at their handles")
        (is (seq (chain/owed-preserving-drops kb))
            "the rollback notes the drop it owes")))))

(tu/deftest-kb a-refused-edit-rollback-keeps-a-covered-firing-the-baseline-held
  (let [{:keys [claim1 claim2 claim1-ctx claim2-ctx observe]} (covered-scenario kb)]
    (binding [chain/*drop-covered?* false
              chain/*drop-preserving-witnesses?* false]
      (v/assert kb claim1 claim1-ctx)
      (v/assert kb claim2 claim2-ctx))
    (reset! (reasoning/owed-drops kb) #{})
    (let [[h0 v0] (observe)]
      (is (= 2 (count v0)) "the baseline holds both firings")
      (is (thrown? clojure.lang.ExceptionInfo
                   (v/edit! kb {:remove [(v/handle-of kb claim1 claim1-ctx)]}
                            {:max-ms 0})))
      (let [[h v b] (observe)]
        (is b "the conclusion stays believed")
        (is (= h0 h) "the conclusion keeps its handle")
        (is (= (set (keys v0)) (set (keys v)))
            "the rollback keeps both firings at their handles")))))

(tu/deftest-kb a-tagged-preserving-rule-believes-its-conclusion-in-either-arrival-order
  (doseq [far-first? [true false]]
    (tu/with-terms [rel side top far mid seen CxBase CxRight CxJoin]
      (let [claim-a (list rel far top)
            claim-b (list rel side mid)
            rule    (list 'set/oneJustificationRule
                          (list 'set/forwardRule
                                (list 'implies (list rel '?x '?y) (list seen '?x '?y))))]
        (doseq [[sub sup] [[CxRight CxBase] [CxJoin CxBase] [CxJoin CxRight]]]
          (v/assert kb (list 'genlCx sub sup) ctx {:strength :monotonic}))
        (v/assert kb (list 'genl far side) CxBase)
        (v/assert kb (list 'genl mid top) CxRight)
        (v/assert kb (list 'transitiveInArgInverse rel 1 'genl) CxBase)
        (v/assert kb (list 'transitiveInArgInverse rel 2 'genl) CxBase)
        (v/assert kb rule CxBase)
        (if far-first?
          (do (v/assert kb claim-a CxBase)
              (v/assert kb claim-b CxRight))
          (do (v/assert kb claim-b CxRight)
              (v/assert kb claim-a CxBase)))
        (let [h (v/handle-of kb (list seen far mid) CxRight)]
          (is (some? h) (str "far-first? " far-first? " the conclusion is stored"))
          (is (boolean (and h (v/believed? kb h)))
              (str "far-first? " far-first? " the conclusion is believed"))
          (is (= 1 (count (when h (v/justification-verdicts kb h CxRight))))
              (str "far-first? " far-first? " one justification")))))))

(tu/deftest-kb a-tagged-preserving-rule-recovers-the-conclusion-its-stale-firing-withheld
  (tu/with-terms [rel side top far mid seen CxBase CxRight CxJoin]
    (let [claim-a (list rel far top)
          claim-b (list rel side mid)
          rule    (list 'set/oneJustificationRule
                        (list 'set/forwardRule
                              (list 'implies (list rel '?x '?y) (list seen '?x '?y))))]
      (doseq [[sub sup] [[CxRight CxBase] [CxJoin CxBase] [CxJoin CxRight]]]
        (v/assert kb (list 'genlCx sub sup) ctx {:strength :monotonic}))
      (v/assert kb (list 'genl far side) CxBase)
      (v/assert kb (list 'genl mid top) CxRight)
      (v/assert kb (list 'transitiveInArgInverse rel 1 'genl) CxBase)
      (v/assert kb (list 'transitiveInArgInverse rel 2 'genl) CxBase)
      (v/assert kb rule CxBase)
      (binding [chain/*drop-covered?* false
                chain/*drop-preserving-witnesses?* false]
        (v/assert kb claim-b CxRight)
        (v/assert kb claim-a CxBase))
      (reset! (reasoning/owed-drops kb) #{})
      (v/recover kb)
      (let [h (v/handle-of kb (list seen far mid) CxRight)]
        (is (some? h) "recover re-places the conclusion")
        (is (boolean (and h (v/believed? kb h))) "and believes it")
        (is (= 1 (count (when h (v/justification-verdicts kb h CxRight))))
            "on one justification")))))
