;; SPDX-License-Identifier: SSPL-1.0
;; Copyright © 2026 Vaelii LLC and the Vaelii contributors.
(ns vaelii.ontology-rules-test
  "The shipped rules read against each other: no rule covers another, every negated
  conclusion the ontology can clash with is stated as an exception, and the arity rules
  clash in neither direction.  The KB is `ontology-test`'s, the starter and the
  test-world.  The tests are a namespace apart from `ontology-test` so that
  scripts/ci-shard.sh can put them on a different CI shard."
  (:require [clojure.set :as set]
            [clojure.test :refer [deftest is testing use-fixtures]]
            [vaelii.core :as v]
            [vaelii.impl.integrity :as integrity]
            [vaelii.test-util :as tu]
            [vaelii.world :as world]))

(use-fixtures :once (tu/loaded (fn [kb] (-> kb tu/load-starter! world/load-into))))
(use-fixtures :each (tu/neutral))

;; ---- the shipped rules, read against each other --------------------------

(tu/deftest-kb no-shipped-rule-is-covered-by-another
  (let [q (:subsumption (v/kb-quality kb {:limit 100}))]
    (is (pos? (:total q)) "the reading ran over rules rather than over nothing")
    (is (not (:truncated? q)) "and over all of them")
    (is (zero? (:subsumed-count q))
        (str "covered: " (pr-str (mapv (juxt :by-sentence :sentence) (:subsumed q)))))))

(tu/deftest-kb a-part-is-located-and-owned-where-its-whole-is-for-an-open-query
  ;; CxMereology's two forward rules, read from a context that sees CxMereology and not
  ;; CxWell: query and prove answer the open goal ask? confirms, two parthood steps down.
  (tu/with-terms [CxParts Ada Car Engine Piston Garage]
    (v/assert kb (list 'genlCx CxParts 'CxMereology) 'CxUniverse)
    (doseq [s [(list 'person Ada) (list 'vehicle Car) (list 'tangible Engine)
               (list 'tangible Piston) (list 'building Garage)
               (list 'tangiblePartOf Engine Car) (list 'tangiblePartOf Piston Engine)
               (list 'locatedIn Car Garage) (list 'owns Ada Car)]]
      (v/assert kb s CxParts))
    (is (v/ask? kb (list 'locatedIn Piston Garage) CxParts) "two parthood steps down")
    (is (= [{'?w Garage}] (v/query kb (list 'locatedIn Piston '?w) CxParts)))
    (is (seq (v/prove kb (list 'locatedIn Piston '?w) CxParts)))
    (is (= #{{'?x Car} {'?x Engine} {'?x Piston}}
           (set (v/query kb (list 'locatedIn '?x Garage) CxParts)))
        "a goal open at the part reads the stored locatedIn facts")
    (is (= #{{'?p Car} {'?p Engine} {'?p Piston}}
           (set (v/query kb (list 'owns Ada '?p) CxParts))))
    (is (not (v/ask? kb (list 'locatedIn Garage Piston) CxParts)))))

(defn- clash-names?
  "Does a standing `contradictions` or `conflicts` nogood's side name a term in `terms`?"
  [kb terms]
  (boolean (some #(some (set terms) (flatten (map :sentence (:sides %))))
                 (concat (v/contradictions kb) (v/conflicts kb)))))

(tu/deftest-kb a-separately-owned-part-is-not-owned-with-its-whole
  (tu/with-terms [CxLease Ann Car1 Engine1 Battery1]
    (v/assert kb (list 'genlCx CxLease 'CxMereology) 'CxUniverse)
    (doseq [s [(list 'person Ann) (list 'vehicle Car1) (list 'tangible Engine1)
               (list 'tangible Battery1) (list 'tangiblePartOf Engine1 Car1)
               (list 'tangiblePartOf Battery1 Car1) (list 'owns Ann Car1)
               (list 'not (list 'owns Ann Battery1))]]
      (v/assert kb s CxLease {:strength :monotonic}))
    (testing (str "a car sold with a leased traction battery: every fact is known-true, so a"
                  " strict owns rule would clash with the denial, and the default yields to it")
      (is (not (v/ask? kb (list 'owns Ann Battery1) CxLease)) "the leased battery is not the buyer's")
      (is (not (clash-names? kb [Ann Battery1])) "and no clash is reported")
      (is (v/ask? kb (list 'owns Ann Engine1) CxLease) "a second part is still the buyer's"))))

(tu/deftest-kb a-default-denial-of-a-part-is-an-exception-not-a-tie
  (tu/with-terms [CxLease Ann Car1 Battery1]
    (v/assert kb (list 'genlCx CxLease 'CxMereology) 'CxUniverse)
    (doseq [s [(list 'person Ann) (list 'vehicle Car1) (list 'tangible Battery1)
               (list 'tangiblePartOf Battery1 Car1) (list 'owns Ann Car1)]]
      (v/assert kb s CxLease {:strength :monotonic}))
    (v/assert kb (list 'not (list 'owns Ann Battery1)) CxLease {:strength :default})
    (testing (str "the denial is a default, so only the exception's ?part-itself arm, through"
                  " tangiblePartOf's reflexivity, keeps the owns default from tying with it")
      (is (not (v/ask? kb (list 'owns Ann Battery1) CxLease)) "the leased battery is not the buyer's")
      (is (v/ask? kb (list 'not (list 'owns Ann Battery1)) CxLease) "the denial is believed")
      (is (not (clash-names? kb [Ann Battery1])) "and no clash is reported"))))

(defn- narrower-slice-denial!
  "States the whole's owns in CxLease and Ann's denial of the battery in its 2020 slice at
  `strength`, and returns the 2020 slice."
  [kb strength CxLease Ann Car1 Battery1]
  (v/assert kb (list 'genlCx CxLease 'CxMereology) 'CxUniverse)
  (doseq [s [(list 'person Ann) (list 'vehicle Car1) (list 'tangible Battery1)
             (list 'tangiblePartOf Battery1 Car1) (list 'owns Ann Car1)]]
    (v/assert kb s CxLease {:strength :monotonic}))
  (let [slice (list 'CxTimeFn CxLease '(YearFn 2020))]
    (v/assert kb (list 'not (list 'owns Ann Battery1)) slice {:strength strength})
    slice))

(tu/deftest-kb a-monotonic-denial-in-a-narrower-slice-wins-there-by-strength
  (tu/with-terms [CxLease Ann Car1 Battery1]
    (let [slice (narrower-slice-denial! kb :monotonic CxLease Ann Car1 Battery1)
          o (list 'owns Ann Battery1)]
      (testing (str "the denial is stated only in a slice of the context the whole's owns is"
                    " stated in, so it wins over the inherited default by strength in that slice"
                    " and every context that sees it, and the whole's context still concludes"
                    " the part is the buyer's")
        (is (v/ask? kb o CxLease) "the battery is the buyer's in CxLease")
        (is (v/ask? kb o (list 'CxTimeFn CxLease '(YearFn 2021))) "and in a slice outside the denial's")
        (is (not (v/ask? kb o slice)) "not in the slice the denial is stated in")
        (is (not (v/ask? kb o (list 'CxTimeFn CxLease '(MonthFn 2020 3)))) "nor in a slice inside it")
        (is (not (clash-names? kb [Ann Battery1])) "and no clash is reported")))))

(tu/deftest-kb ^:red a-default-denial-in-a-narrower-slice-holds-the-default-back-there
  (tu/with-terms [CxLease Ann Car1 Battery1]
    (let [slice (narrower-slice-denial! kb :default CxLease Ann Car1 Battery1)
          o (list 'owns Ann Battery1)]
      (testing (str "the denial is a default, so only the exception, holding in the slice below"
                    " the placement, keeps the inherited owns default from tying with it there"
                    " (red, vaelii#380: its blocker is the reflexive pair"
                    " (tangiblePartOf Battery1 Battery1), which the prover answers and no"
                    " stored fact states)")
        (is (v/ask? kb o CxLease) "the battery is the buyer's in CxLease")
        (is (v/ask? kb o (list 'CxTimeFn CxLease '(YearFn 2021))) "and in a slice outside the denial's")
        (is (not (v/ask? kb o slice)) "not in the slice")
        (is (not (v/ask? kb o (list 'CxTimeFn CxLease '(MonthFn 2020 3)))) "nor in a slice inside it")
        (is (v/ask? kb (list 'not o) slice) "the denial is believed in the slice")
        (is (not (clash-names? kb [Ann Battery1])) "and no clash is reported")))))

(tu/deftest-kb ^:red a-default-denial-of-a-middle-whole-in-a-narrower-slice-holds-back-its-parts
  (tu/with-terms [CxLease Ann Car1 Battery1 Cell1]
    (let [slice (narrower-slice-denial! kb :default CxLease Ann Car1 Battery1)]
      (doseq [s [(list 'tangible Cell1) (list 'tangiblePartOf Cell1 Battery1)
                 (list 'tangiblePartOf Cell1 Car1)]]
        (v/assert kb s CxLease {:strength :monotonic}))
      (testing (str "the battery's denial holds in the slice, so the cell, a part of the battery,"
                    " is not the buyer's there (red, vaelii#380: the firing from the battery"
                    " as the whole has a prover-answered reflexive blocker)")
        (is (v/ask? kb (list 'owns Ann Cell1) CxLease) "the cell is the buyer's in CxLease")
        (is (not (v/ask? kb (list 'owns Ann Cell1) slice)) "not in the slice")
        (is (not (v/ask? kb (list 'owns Ann Cell1) (list 'CxTimeFn CxLease '(MonthFn 2020 3))))
            "nor in a slice inside it")))))

(tu/deftest-kb a-part-inside-a-separately-owned-part-is-not-owned-with-the-outer-whole
  (tu/with-terms [CxLease Ann Lessor1 Car1 Battery1 Cell1]
    (v/assert kb (list 'genlCx CxLease 'CxMereology) 'CxUniverse)
    (doseq [s [(list 'person Ann) (list 'organization Lessor1) (list 'vehicle Car1)
               (list 'tangible Battery1) (list 'tangible Cell1)
               (list 'tangiblePartOf Battery1 Car1) (list 'tangiblePartOf Cell1 Battery1)
               (list 'tangiblePartOf Cell1 Car1)
               (list 'owns Ann Car1) (list 'not (list 'owns Ann Battery1))
               (list 'owns Lessor1 Battery1) (list 'not (list 'owns Lessor1 Car1))]]
      (v/assert kb s CxLease {:strength :monotonic}))
    (testing (str "a cell of the leased battery, stated a part of the car outright too: for Ann the"
                  " battery is between the car and the cell, and for Lessor1 the battery is the owned whole")
      (is (not (v/ask? kb (list 'owns Ann Cell1) CxLease)) "the cell is not the buyer's")
      (is (v/ask? kb (list 'owns Lessor1 Cell1) CxLease) "the cell is the lessor's")
      (is (not (clash-names? kb [Ann Lessor1 Battery1 Cell1])) "and no clash is reported"))))

(tu/deftest-kb a-part-shared-by-two-separately-owned-wholes-is-owned-from-each
  (tu/with-terms [CxLease Ann Lessor1 Car1 Engine1 Battery1 Cell2]
    (v/assert kb (list 'genlCx CxLease 'CxMereology) 'CxUniverse)
    (doseq [s [(list 'person Ann) (list 'organization Lessor1) (list 'vehicle Car1)
               (list 'tangible Engine1) (list 'tangible Battery1) (list 'tangible Cell2)
               (list 'tangiblePartOf Engine1 Car1) (list 'tangiblePartOf Battery1 Car1)
               (list 'tangiblePartOf Cell2 Battery1) (list 'tangiblePartOf Cell2 Engine1)
               (list 'owns Ann Car1) (list 'owns Ann Engine1) (list 'not (list 'owns Ann Battery1))
               (list 'owns Lessor1 Battery1) (list 'not (list 'owns Lessor1 Car1))]]
      (v/assert kb s CxLease {:strength :monotonic}))
    (testing (str "a cell of both the leased battery and the engine Ann owns: owns is not"
                  " exclusive, so the cell is concluded Ann's from the engine and the lessor's"
                  " from the battery")
      (is (v/ask? kb (list 'owns Ann Cell2) CxLease) "the cell is the buyer's, from the engine")
      (is (v/ask? kb (list 'owns Lessor1 Cell2) CxLease) "the cell is the lessor's, from the battery")
      (is (not (clash-names? kb [Ann Lessor1 Engine1 Battery1 Cell2])) "and no clash is reported"))))

(tu/deftest-kb a-generated-rule-is-not-exempt-from-the-subsumption-reading
  ;; The reading does not spare a rule for having been generated by a generator: a
  ;; mapping fact over a type and a second over its subtype mint two rules, and the
  ;; narrower one fires nowhere the broader does not.
  (tu/with-terms [broad_type narrow_type outcome_type generatesType]
    (v/assert kb (list 'genl broad_type 'thing) 'CxUniverse)
    (v/assert kb (list 'genl narrow_type broad_type) 'CxUniverse)
    (v/assert kb (list 'genl outcome_type 'thing) 'CxUniverse)
    (v/assert kb (list 'implies (list generatesType '?type)
                       (list 'implies (list '?type '?x) (list outcome_type '?x))) 'CxUniverse {:direction :forward})
    (doseq [type [broad_type narrow_type]]
      (v/assert kb (list generatesType type) 'CxUniverse))
    (let [rule (fn [type] (list 'implies (list type '?x) (list outcome_type '?x)))
          pair [(v/handle-of kb (rule broad_type) 'CxUniverse)
                (v/handle-of kb (rule narrow_type) 'CxUniverse)]
          q (:subsumption (v/kb-quality kb {:limit 100}))]
      (is (every? some? pair) "both rules are generated")
      (is (not (:truncated? q)))
      (is (some #(= pair [(:by %) (:subsumed %)]) (:subsumed q))
          "the narrower generated rule is reported as covered"))))

(defn- rule-clashes-everywhere
  "Every finding of the kb-integrity rule-clash `categories` over the whole KB: the union
  of the sweeps from each leaf context, since a pair a context sees is seen by every
  context below it, read in one pairing over the leaves.  A finding's `:context` is the
  leaf that judged it, so the union drops it and holds each pair once."
  [kb categories]
  (let [leaves (filter #(= #{%} (set (v/context-down kb %))) (v/contexts kb))]
    (into #{}
          (comp (mapcat #(:findings (integrity/rule-clash-findings
                                     kb leaves nil (= :rule-clash-review %))))
                (map #(dissoc % :context)))
          categories)))

(tu/deftest-kb every-negated-conclusion-the-ontology-can-clash-with-is-stated-as-an-exception
  ;; kb-integrity's rule-clash pairing, and the structure of what it finds here is the
  ;; finding.
  ;; Every pair whose conclusions contradict outright — a bird's flight against a
  ;; penguin's, wakefulness against sleep, life against death, and the shepherd boy's
  ;; credibility against his lying — is one of the two rules **stating** the other as an
  ;; `exceptWhen`, which is what `:excepted` marks.  Nothing else is left: the arity table
  ;; would be `:functional` pairs, each two of the classification rules concluding a
  ;; different `(arity ?p n)` for one `?p`, and the five exact classes are separated, so no
  ;; `?p` satisfies two antecedents and the pairs are unreachable rather than unstated
  ;; (docs/integrity.md).
  ;;
  ;; The arity floors would be 82 `:disjoint` pairs.  A floor rule reads `(arity ?r ?n)`
  ;; with `(lessThan k ?n)` and concludes `(at_least_… ?r)`, which is disjoint from every
  ;; exact class of k places or fewer, and a rule concluding that class or claiming that
  ;; arity binds the same `?r` to exactly k places or fewer.  The arity table is
  ;; functional, `(functional arity)` concluding `(functionalInArg arity 2)`, so no `?r`
  ;; satisfies both antecedents, and `functional-slot-conflicted?` drops every such pair
  ;; as unreachable.
  ;;
  ;; No `:disjoint` pair is left.  CxCriedWolf's `lied_before → liar` concludes a person,
  ;; and two kinds of rule conclude a type disjoint from one: the signed refinements of
  ;; `integer` and the relation classifications (arity, `bijective_predicate`, the arity classes).
  ;; No ground term satisfies both antecedents of any such pair — nothing is a person and
  ;; an integer or a relation — and the checker reads that off the
  ;; `arg` declarations: `(arg lied_before 1 person)` types the liar rule's variable a
  ;; `person`, disjoint from what the other rule states or concludes about the same term,
  ;; so `arg-type-conflicted?` drops every such pair as unreachable (vaelii#95).
  ;;
  ;; Eight pairs are left unexcepted on purpose.  A proper reading's definition concludes a
  ;; proper tangible part or a proper sub-situation, so a part; `TimeIntersectionFn`'s four
  ;; definitions conclude that an intersection is a subtime of each argument, and a
  ;; subinterval of each where both are intervals, so a part; and `subtimeOf`'s two
  ;; definitions conclude that an instant a time includes, and a time part of a time, is a
  ;; subtime of it, so a part.  The root rule `(properPartOf x y) → (not (partOf y x))`
  ;; denies each.  Each fires for one tuple only where the facts already contradict the
  ;; root rule: a part whose whole is stated a proper part of it, or a time stated a proper
  ;; part of its intersection with another, of an instant it includes or of its part.  All
  ;; eight rules are strict definitions, so that clash is the one the facts owe, and an
  ;; exception would hide it.  abstract.txt acknowledges the two proper readings' pairs and
  ;; time.txt the other six with `acknowledgedFinding`, so they are `:rule-clash-review`
  ;; findings carrying that reason and no live `:rule-clash` finding is left.
  ;;
  ;; The rigidity-kind transfer pairs are review findings too.  Seven pair two rules concluding
  ;; disjoint rigidity kinds of one relation, which fire together only where the facts
  ;; already give it two kinds, and core.txt acknowledges them.  CxNormalPhysicalConditions'
  ;; metal-is-solid and mercury-is-liquid defaults make no pair: solid and liquid are
  ;; diachronicallyDisjoint, not disjoint, and the metal rule states mercury as its exception.
  (let [live        (rule-clashes-everywhere kb #{:rule-clash})
        pairs       (rule-clashes-everywhere kb #{:rule-clash-review})
        kinds       (frequencies (map :kind (concat live pairs)))
        root-denial '(implies (properPartOf ?part ?whole) (not (partOf ?whole ?part)))
        no-flight   '(implies (penguin ?x) (not (able ?x flying)))
        can-rule?   #(and (seq? %) (= 'implies (first %)) (= 'can (first (nth % 2))))
        definition? #(or (some #{root-denial} (:sentences %))
                         (and (some #{no-flight} (:sentences %)) (some can-rule? (:sentences %))))
        rigidity    '#{time_invariant_relation time_agnostic_relation time_varying_relation
                       eternal_predicate situation_predicate genetic_kinship_predicate chosen_kinship_predicate}
        rigidity?   (fn [pair] (every? #(contains? rigidity (first (nth % 2))) (:sentences pair)))
        versions    '{geneticVersionOf GeneticKinFn chosenVersionOf ChosenKinFn}
        copy-rule   (fn [pair]
                      (some (fn [sentence]
                              (let [antecedent  (second sentence)
                                    consequence (nth sentence 2)
                                    target      (second consequence)
                                    version     (when (and (seq? antecedent) (= 'and (first antecedent)))
                                                  (some #(when (and (versions (first %)) (= target (nth % 2)))
                                                           (first %))
                                                        (rest antecedent)))]
                                (when (and (#{'arity 'unbounded_arity_predicate 'binary_predicate 'symmetric} (first consequence))
                                           version)
                                  {:sentence sentence :constructor (versions version)
                                   :kind (first consequence)})))
                            (:sentences pair)))
        arity-copy? #(= 'arity (:kind (copy-rule %)))
        policy-copy? #(= 'unbounded_arity_predicate (:kind (copy-rule %)))
        class-copy? #(contains? #{'binary_predicate 'symmetric} (:kind (copy-rule %)))
        signature   (fn [pair]
                      (let [{:keys [sentence constructor kind]} (copy-rule pair)
                            other (first (remove #{sentence} (:sentences pair)))]
                        [constructor (first (second other))
                         (if (= kind 'arity) (nth (nth other 2) 2) (first (nth other 2)))]))
        acked       (filter :acknowledged pairs)
        definitions (remove #(or (rigidity? %) (arity-copy? %) (policy-copy? %) (class-copy? %)) acked)]
    (is (empty? live)
        (str "live clashes: " (pr-str (mapv (juxt :kind :sentences) live))))
    (is (= {:negation 13 :disjoint 156 :functional 10} kinds)
        (str "The symmetry fold adds two acknowledged pairs and 56 inert pairs: 55 from its necessary direction and one with the inert asymmetric definition. Clashes: "
             (pr-str (mapv (juxt :kind :sentences) (concat live pairs)))))
    (is (every? #(or (:excepted %) (:acknowledged %)) (filter #(= :negation (:kind %)) pairs))
        "negation clashes are excepted or acknowledged")
    (is (every? :excepted (remove #(or (rigidity? %) (policy-copy? %) (class-copy? %) (:inert %))
                                  (filter #(= :disjoint (:kind %)) pairs)))
        "every other disjoint pair with a live rule is excepted")
    (is (= 14 (count (filter #(and (:inert %) (some (fn [s] (and (#{'fixed_arity_predicate 'fixed_arity_function 'unbounded_arity_predicate 'unbounded_arity_function} (first (nth s 2)))
                                                                 (symbol? (second (nth s 2)))))
                                                    (:sentences %))) pairs)))
        "the four inert arity-policy intersections pair, review-only, with the unbounded-policy copies, the exact-class and symmetry copies and the associative meet rule, and the two unbounded-policy copies conclude of an unbounded reading")
    (is (= 14 (count (filter rigidity? acked)))
        "the seven existing transfers and seven kinship branch contracts are acknowledged")
    (is (= 9 (count definitions))
        "the root denial meets the two proper readings', TimeIntersectionFn's four and subtimeOf's two definitions, unexcepted, and CxBiology's penguin flight denial meets the strict membership rule (intersection can able may) generates, since can is a spec of able; it fires only for a penguin stated able to fly, so CxBiology acknowledges it as the other eight are")
    (is (every? definition? definitions) "and those are the nine other acknowledged pairs")
    (is (= (set (for [constructor '[GeneticKinFn ChosenKinFn]
                      [kind n] '[[unary 1] [binary 2] [ternary 3] [quaternary 4] [quinary 5]]]
                  [constructor kind n]))
           (set (map signature (filter arity-copy? acked))))
        "exactly the two arity-preserving constructors meet the five exact classes")
    (is (= 10 (count (filter arity-copy? acked))))
    (is (= (set (for [constructor '[GeneticKinFn ChosenKinFn]
                      [antecedent consequence] '[[and equivalence_relation] [and empty]
                                                 [bijective_predicate injective_predicate] [bijective_predicate surjective_predicate]
                                                 [equivalence_relation reflexive]
                                                 [equivalence_relation symmetric]
                                                 [equivalence_relation transitive]
                                                 [injective_predicate functional] [surjective_predicate functional]
                                                 [and bijective_predicate] [and symmetric]]]
                  [constructor antecedent consequence]))
           (set (map signature (filter policy-copy? acked))))
        "the unbounded-policy reviews name only the fixed unary/binary metadata contracts")
    (is (= 22 (count (filter policy-copy? acked))))
    (let [class-copies (filter class-copy? pairs)
          concluded    (fn [pair] (let [{:keys [sentence constructor kind]} (copy-rule pair)]
                                    [constructor kind (first (nth (first (remove #{sentence} (:sentences pair))) 2))]))]
      (let [concluded-set (set (map concluded class-copies))
            arity-classes (set (for [constructor '[GeneticKinFn ChosenKinFn]
                                     kind '[binary_predicate symmetric]
                                     consequence '[at_least_ternary at_least_quaternary at_least_quinary
                                                   unary ternary quaternary quinary empty
                                                   unbounded_arity_predicate unary_predicate
                                                   ternary_predicate quaternary_predicate
                                                   quinary_predicate]]
                                 [constructor kind consequence]))]
        (is (set/subset? arity-classes concluded-set)
            "the exact-class and symmetry copies meet every rule that concludes another arity class of a reading")
        (is (every? #(= 'asymmetric (nth % 2)) (remove arity-classes concluded-set))
            "and otherwise only the inert definition of asymmetric"))
      (is (= 58 (count class-copies)))
      (is (= 40 (count (filter :acknowledged class-copies)))
          "36 pairs over one input, and four of a class copy and an unbounded-policy copy over two inputs sharing a reading.  (arg arityMin 1 unbounded_arity) keeps an arityMin floor rule from pairing with a binary or symmetric reading")
      (is (every? #(or (:acknowledged %) (:inert %)) class-copies)
          "each is acknowledged, or pairs with an inert classification rule and is review-only"))
    (is (every? #(not (:excepted %)) acked))))

(tu/deftest-kb a-type-relation-predicate-relates-predicates
  ;; Every argument of a type_relation_predicate is a predicate: the kinds it relates are
  ;; unary predicates, and genl relates predicate specializations of any arity as well.
  ;; core.txt concludes that forward from the relation kind, as (args ?relation predicate).
  (testing "disjoint's arguments derive as predicates"
    (is (= [{'?t 'predicate}] (v/query kb '(args disjoint ?t) 'CxUniverse))))
  (testing "and genl's, whose binary-predicate edges are predicates and not unary ones"
    (is (= [{'?t 'predicate}] (v/query kb '(args genl ?t) 'CxUniverse)))
    (is (v/ask? kb '(genl performedBy doneBy) 'CxUniverse)))
  (testing "the declaration reaches the rule-clash reading"
    ;; `(unary ?type) (disjoint ?type ?type) → (empty ?type)` demands ?type be a predicate
    ;; through disjoint's args, and `(function ?r) (arity ?r 1) → (unary_function ?r)` places
    ;; the same term under function.  predicate and function are disjoint, so the pair is
    ;; unreachable and arg-type-conflicted? drops it.
    (let [pairs (:pairs (:clashes (v/kb-quality kb {:limit 100})))]
      (is (not-any? (fn [pair]
                      (let [symbols (set (mapcat flatten (:sentences pair)))]
                        (and (contains? symbols 'empty) (contains? symbols 'unary_function))))
                    pairs)
          "the empty/unary_function pair is excluded by the predicate/function argument contract"))))

(tu/deftest-kb the-arity-rules-clash-with-each-other-in-neither-direction
  ;; The rule-clash pairing's own half of the arity separation.  The generator generates one rule per
  ;; exact class, and two of them conclude two arities for one relation only where the
  ;; relation holds both classes — which `(disjoint unary binary)` and its two peers
  ;; refuse on the antecedents.  No `?relation` satisfies two of them, so the pair is
  ;; unreachable rather than unstated (docs/integrity.md).
  ;;
  ;; `(partition thing tangible intangible)` makes a relation-classification conclusion and a
  ;; story-predicate conclusion disjoint, so the arity rules would pair with CxCriedWolf's
  ;; `lied_before → liar` if the checker read only the conclusions.  It reads the
  ;; antecedents' `arg` declarations too: `(arg arity 1 relation)` types the arity rule's
  ;; variable a `relation`, disjoint from the `person` the paired rule concludes, so
  ;; `arg-type-conflicted?` drops the pair as unreachable (vaelii#95).  The arity table
  ;; has only the constructor-copy review pairs inventoried above. An arity floor binds one relation
  ;; above and at or below one length, and `functional-slot-conflicted?` drops that pair, so
  ;; the floors pair with nothing but the exact-class and symmetry copies inventoried above either.
  (let [all-pairs (rule-clashes-everywhere kb #{:rule-clash :rule-clash-review})
        suffix-meaning '(implies (and (symmetric_intersection_type_suffix ?types)
                                      (listOf ?types ?head . ?tail))
                                 (symmetric ?head))
        suffix-pair? #(some #{suffix-meaning} (:sentences %))
        suffix-pairs (filter suffix-pair? all-pairs)
        pairs (remove suffix-pair? all-pairs)
        about   (fn [f] (filter (fn [p] (some #(some #{f} (flatten %)) (:sentences p)))
                                pairs))]
    (is (= 55 (count suffix-pairs)))
    (is (every? :inert suffix-pairs))
    (is (not-any? :excepted suffix-pairs))
    (is (= 16 (count (filter #(some (fn [s] (some #{'arity} (flatten s)))
                                    (:sentences %)) suffix-pairs))))
    (let [copies '#{(implies (and (geneticVersionOf ?predicate ?version) (arity ?predicate ?arity))
                             (arity ?version ?arity))
                    (implies (and (chosenVersionOf ?predicate ?version) (arity ?predicate ?arity))
                             (arity ?version ?arity))
                    (implies (and (geneticVersionOf ?predicate ?version) (binary_predicate ?predicate))
                             (binary_predicate ?version))
                    (implies (and (chosenVersionOf ?predicate ?version) (binary_predicate ?predicate))
                             (binary_predicate ?version))
                    (implies (and (geneticVersionOf ?predicate ?version) (symmetric ?predicate))
                             (symmetric ?version))
                    (implies (and (chosenVersionOf ?predicate ?version) (symmetric ?predicate))
                             (symmetric ?version))}
          asymmetry   '(implies (and (anti_symmetric ?p) (irreflexive ?p)) (asymmetric ?p))
          other-pairs (remove #(or (some copies (:sentences %)) (some #{asymmetry} (:sentences %)))
                              (about 'arity))]
      (is (empty? other-pairs)
          (str "the arity table has no other pairs: " (pr-str (mapv :sentences other-pairs))))
      (is (empty? (remove #(some copies (:sentences %)) (about 'unary_predicate)))
          (str "nor do the classes: " (pr-str (mapv :sentences (about 'unary_predicate)))))
      ;; A floor read as a guard in an antecedent constrains which relations a rule reaches,
      ;; and a pair over that rule's conclusion belongs to the conclusion's reading.  So the
      ;; floors are checked where a rule concludes one.
      (let [concludes (fn [f] (filter (fn [p] (and (some #(some #{f} (flatten (list (last %))))
                                                         (:sentences p))
                                                   (not-any? copies (:sentences p))))
                                      pairs))]
        (doseq [floor '[at_least_binary at_least_ternary at_least_quaternary at_least_quinary]]
          (is (empty? (concludes floor))
              (str "nor does " floor ": " (pr-str (mapv :sentences (concludes floor))))))))))

(tu/deftest-kb a-predicate-is-at-most-one-of-the-three-arity-classifications
  ;; The declaration that empties the reading above.  A predicate takes one number of
  ;; arguments, so a second classification is stored as a disjoint clash with the first,
  ;; which the settle weighs.
  (testing "the three pairs are separated, and pairwise — not by a mark on predicate"
    (is (v/disjoint? kb 'unary_predicate 'binary_predicate))
    (is (v/disjoint? kb 'unary_predicate 'ternary_predicate))
    (is (v/disjoint? kb 'binary_predicate 'ternary_predicate))
    (is (not (v/disjoint? kb 'binary_predicate 'instance_relation_predicate))
        "arity is both, so a sibling_disjoint mark on predicate would be too wide"))
  (testing "and the second classification is a clash, in either order"
    (tu/with-terms [zebraOf yakOf]
      (v/assert kb (list 'unary_predicate zebraOf) 'CxUniverse)
      (is (tu/stored-in-clash? kb (list 'binary_predicate zebraOf) 'CxUniverse))
      (v/assert kb (list 'binary_predicate yakOf) 'CxUniverse)
      (is (tu/stored-in-clash? kb (list 'unary_predicate yakOf) 'CxUniverse))))
  (testing "a mark below binary_predicate carries the separation with it"
    (tu/with-terms [emuOf]
      (v/assert kb (list 'functional emuOf) 'CxUniverse)
      (is (tu/stored-in-clash? kb (list 'ternary_predicate emuOf) 'CxUniverse))))
  (testing "belief-filtered: retracting the first frees the second"
    (tu/with-terms [oxOf]
      (let [h (v/assert kb (list 'unary_predicate oxOf) 'CxUniverse)]
        (is (tu/stored-in-clash? kb (list 'ternary_predicate oxOf) 'CxUniverse))
        (v/retract! kb h)
        (is (v/ask? kb (list 'ternary_predicate oxOf) 'CxUniverse))
        (is (not-any? #(some #{(v/handle-of kb (list 'ternary_predicate oxOf) 'CxUniverse)}
                             (:nogood %))
                      (concat (v/contradictions kb) (v/conflicts kb)))))))
  (testing "and scoped: two contexts neither of which sees the other keep both"
    (tu/with-terms [ibisOf CxLeft CxRight CxBelowLeft]
      (v/assert kb (list 'genlCx CxLeft 'CxUniverse) 'CxUniverse)
      (v/assert kb (list 'genlCx CxRight 'CxUniverse) 'CxUniverse)
      (v/assert kb (list 'genlCx CxBelowLeft CxLeft) 'CxUniverse)
      (v/assert kb (list 'unary_predicate ibisOf) CxLeft)
      (is (v/assert kb (list 'binary_predicate ibisOf) CxRight)
          "neither context sees the other, so both classifications stand")
      (is (tu/stored-in-clash? kb (list 'ternary_predicate ibisOf) CxBelowLeft)
          "the descendant sees the first classification, so the third clashes with it"))))

(tu/deftest-kb only-the-two-kinship-copies-are-acknowledged-for-the-symmetry-fold
  (let [pair-for? (fn [copy pair]
                    (and (not (:inert pair))
                         (some (fn [sentence]
                                 (and (= 'unbounded_arity_predicate (first (nth sentence 2)))
                                      (some #{copy} (tree-seq coll? seq (second sentence)))))
                               (:sentences pair))
                         (some (fn [sentence]
                                 (and (= 'symmetric (first (nth sentence 2)))
                                      (some #{'intersection} (tree-seq coll? seq (second sentence)))
                                      (some #{'symmetric_intersection_type_suffix}
                                            (tree-seq coll? seq (second sentence)))))
                               (:sentences pair))))
        live (rule-clashes-everywhere kb #{:rule-clash})
        reviewed (rule-clashes-everywhere kb #{:rule-clash-review})]
    (doseq [copy '[chosenVersionOf geneticVersionOf]]
      (let [pairs (filter #(pair-for? copy %) reviewed)]
        (is (= 1 (count pairs)))
        (is (every? :acknowledged pairs))
        (is (not-any? :excepted pairs))
        (is (not-any? #(pair-for? copy %) live))))
    (v/assert kb '(binary_predicate scratchVersionOf) 'CxUniverse)
    (v/assert kb '(implies (and (scratchVersionOf ?predicate ?version)
                                (unbounded_arity ?predicate))
                           (unbounded_arity_predicate ?version))
              'CxUniverse {:direction :forward :strength :monotonic})
    (let [unrelated (filter #(pair-for? 'scratchVersionOf %)
                            (rule-clashes-everywhere kb #{:rule-clash}))]
      (is (= 1 (count unrelated)))
      (is (not-any? :acknowledged unrelated))
      (is (not-any? :excepted unrelated)))))
