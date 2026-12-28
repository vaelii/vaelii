;; SPDX-License-Identifier: SSPL-1.0
;; Copyright © 2026 Vaelii LLC and the Vaelii contributors.
(ns vaelii.metatype-orthogonal-test
  "The higher-order type relations that state many pairs at once: `typeOrthogonal`
  makes every member of a classifier orthogonal to one type, `orthogonalMetatypes`
  makes every member of each named metatype orthogonal to every member of the others,
  `separatedByType` places every member of a classifier under a whole and separates the
  members, and `partitionedByType` is a spec of `separatedByType` that reads its rules.
  The pairs these relations conclude are derived, and the KB does not state them.  The
  upper types `logical` and `quantitative` and the documentation predicate
  `implementationNote` are tested here too."
  (:require [clojure.test :refer [is testing use-fixtures]]
            [vaelii.core :as v]
            [vaelii.test-util :as tu]))

(use-fixtures :once (tu/loaded tu/load-starter!))
(use-fixtures :each (tu/neutral))

(defn- derived-not-stated?
  "Is `(pred a b)` believed in `ctx` with no premise stating it in any context?"
  [kb pred a b ctx]
  (and (true? (v/ask? kb (list pred a b) ctx))
       (not-any? #(v/premise? kb (:id %))
                 (concat (v/sentexes-matching kb (list pred a b) '?ctx)
                         (v/sentexes-matching kb (list pred b a) '?ctx)))))

(defn- forced-conclusions-naming
  "The :forced-conclusion violations whose sentence names one of `terms`: a firing the
  forced-monotonic set held void.  Filtered by term, since the violation log outlives the test that
  filed an entry."
  [kb terms]
  (filter #(and (= :forced-conclusion (:violation %))
                (some terms (flatten (seq (:sentence %)))))
          (v/violations kb)))

;; ---- typeOrthogonal ---------------------------------------------------------

(tu/deftest-kb a-member-of-the-classifier-is-orthogonal-to-the-type
  (tu/with-terms [origin_kind crafted grown edible]
    (doseq [t [crafted grown edible]] (v/assert kb (list 'genl t 'tangible) 'CxUniverse))
    (v/assert kb (list 'metatype origin_kind) 'CxUniverse)
    (v/assert kb (list 'forced_monotonic_predicate origin_kind) 'CxUniverse)
    (v/assert kb (list origin_kind crafted) 'CxUniverse)
    (v/assert kb (list 'typeOrthogonal origin_kind edible) 'CxUniverse)
    (is (true? (v/ask? kb (list 'orthogonal crafted edible) 'CxUniverse)))
    (is (= :orthogonal (v/subsumption-status kb crafted edible)))
    (testing "a member that arrives later is concluded orthogonal too"
      (v/assert kb (list origin_kind grown) 'CxUniverse)
      (is (true? (v/ask? kb (list 'orthogonal grown edible) 'CxUniverse))))
    (is (empty? (forced-conclusions-naming kb #{crafted grown edible})))))

(def ^:private origin-crossers
  "The types every origin_type member (made, natural) is orthogonal to."
  '[organism biological body_part substance food animal])

(tu/deftest-kb what-cuts-across-made-and-natural-is-derived-from-origin-type
  (is (true? (v/ask? kb '(origin_type made) 'CxUniverse)))
  (is (true? (v/ask? kb '(origin_type natural) 'CxUniverse)))
  (doseq [t origin-crossers, o '[made natural]]
    (is (true? (v/ask? kb (list 'typeOrthogonal 'origin_type t) 'CxUniverse)))
    (is (derived-not-stated? kb 'orthogonal t o 'CxUniverse)
        (str "(orthogonal " t " " o ") is derived and not stated"))
    (is (= :orthogonal (v/subsumption-status kb t o)))))

(tu/deftest-kb made-and-natural-cut-across-plant
  (is (true? (v/ask? kb '(typeOrthogonal origin_type plant) 'CxUniverse)))
  (doseq [o '[made natural]]
    (is (derived-not-stated? kb 'orthogonal 'plant o 'CxUniverse)
        (str "(orthogonal plant " o ") is derived and not stated"))
    (is (= :orthogonal (v/subsumption-status kb 'plant o)))))

(def ^:private arity-types
  '[unary binary ternary quaternary quinary fixed_arity bounded_arity
    unbounded_arity at_least_binary at_least_ternary at_least_quaternary at_least_quinary])

(tu/deftest-kb every-relation-wide-arity-class-is-an-arity-type
  (is (= (set arity-types)
         (into #{} (map #(second (:sentence %)))
               (v/sentexes-matching kb '(arity_type ?t) 'CxUniverse))))
  (doseq [t (map #(second (:sentence %))
                 (v/sentexes-matching kb '(relationTypeByArity ?t ?n) 'CxUniverse))]
    (is (true? (v/ask? kb (list 'arity_type t) 'CxUniverse))
        (str t " maps an arity and is an arity_type"))))

(tu/deftest-kb abducibility-is-orthogonal-to-every-arity-type
  (doseq [a arity-types]
    (is (true? (v/ask? kb (list 'arity_type a) 'CxUniverse)) (str a " is an arity_type"))
    (is (derived-not-stated? kb 'orthogonal a 'abducible_predicate 'CxUniverse)
        (str "(orthogonal " a " abducible_predicate) is derived"))
    (is (= :orthogonal (v/subsumption-status kb a 'abducible_predicate)))))

(tu/deftest-kb assertibility-is-orthogonal-to-every-arity-type-and-every-type-order
  (doseq [[classifier members] {'arity_type         arity-types
                                'type_type_by_order '[type metatype meta_metatype]}]
    (is (true? (v/ask? kb (list 'typeOrthogonal classifier 'not_assertible) 'CxUniverse)))
    (doseq [m members]
      (is (derived-not-stated? kb 'orthogonal m 'not_assertible 'CxUniverse)
          (str "(orthogonal " m " not_assertible) is derived from " classifier))
      (is (= :orthogonal (v/subsumption-status kb m 'not_assertible))))))

(tu/deftest-kb a-type-of-each-order-may-be-empty-or-nonempty
  (doseq [o '[type metatype meta_metatype], e '[empty nonempty]]
    (is (derived-not-stated? kb 'orthogonal o e 'CxUniverse)
        (str "(orthogonal " o " " e ") is derived from (typeOrthogonal type_type_by_order " e ")"))))

;; ---- orthogonalMetatypes ----------------------------------------------------

(tu/deftest-kb two-orthogonal-metatypes-cross-every-member-pair
  (tu/with-terms [shape_kind hue_kind round square red blue]
    (doseq [t [round square red blue]] (v/assert kb (list 'genl t 'tangible) 'CxUniverse))
    (doseq [m [shape_kind hue_kind]]
      (v/assert kb (list 'metatype m) 'CxUniverse)
      (v/assert kb (list 'forced_monotonic_predicate m) 'CxUniverse))
    (doseq [[m t] [[shape_kind round] [shape_kind square] [hue_kind red] [hue_kind blue]]]
      (v/assert kb (list m t) 'CxUniverse))
    (v/assert kb (list 'orthogonalMetatypes shape_kind hue_kind) 'CxUniverse)
    (doseq [s [round square], h [red blue]]
      (is (true? (v/ask? kb (list 'orthogonal s h) 'CxUniverse))))
    (is (not (v/ask? kb (list 'orthogonal round square) 'CxUniverse))
        "two members of one metatype are not made orthogonal")))

(tu/deftest-kb three-orthogonal-metatypes-cross-every-pair-of-metatypes
  (tu/with-terms [shape_kind hue_kind size_kind round red big]
    (doseq [t [round red big]] (v/assert kb (list 'genl t 'tangible) 'CxUniverse))
    (doseq [[m t] [[shape_kind round] [hue_kind red] [size_kind big]]]
      (v/assert kb (list 'metatype m) 'CxUniverse)
      (v/assert kb (list 'forced_monotonic_predicate m) 'CxUniverse)
      (v/assert kb (list m t) 'CxUniverse))
    (v/assert kb (list 'orthogonalMetatypes shape_kind hue_kind size_kind) 'CxUniverse)
    (doseq [[a b] [[round red] [round big] [red big]]]
      (is (true? (v/ask? kb (list 'orthogonal a b) 'CxUniverse))
          (str a " and " b " are orthogonal")))))

(tu/deftest-kb location-in-space-and-location-in-time-cross
  (is (true? (v/ask? kb '(orthogonalMetatypes spatiality_type temporality_type) 'CxUniverse)))
  (doseq [s '[spatial aspatial], t '[temporal atemporal]]
    (is (derived-not-stated? kb 'orthogonal s t 'CxUniverse)
        (str "(orthogonal " s " " t ") is derived"))))

;; ---- partitionedByType ------------------------------------------------------

(tu/deftest-kb a-classifier-partitioning-a-whole-places-and-separates-its-members
  (tu/with-terms [stuff_whole stuff_kind wet dry]
    (v/assert kb (list 'genl stuff_whole 'tangible) 'CxUniverse)
    (v/assert kb (list 'metatype stuff_kind) 'CxUniverse)
    (v/assert kb (list stuff_kind wet) 'CxUniverse)
    (v/assert kb (list stuff_kind dry) 'CxUniverse)
    (v/assert kb (list 'partitionedByType stuff_whole stuff_kind) 'CxUniverse)
    (is (true? (v/genl? kb wet stuff_whole 'CxUniverse)))
    (is (true? (v/genl? kb dry stuff_whole 'CxUniverse)))
    (is (true? (v/disjoint? kb wet dry 'CxUniverse)) "the separation reads the derived clique mark")
    (is (true? (v/ask? kb (list 'disjoint_metatype stuff_kind) 'CxUniverse)))
    (is (empty? (forced-conclusions-naming kb #{wet dry})))))

(tu/deftest-kb the-shipped-partitions-by-type-are-binary
  (doseq [[w c members ctx] '[[tangible origin_type [made natural] CxUniverse]
                              [thing spatiality_type [spatial aspatial] CxUniverse]
                              [thing temporality_type [temporal atemporal] CxUniverse]
                              [fixed_order_type type_type_by_order [type metatype meta_metatype] CxUniverse]
                              [vertebrate vertebrate_class [amphibian bird fish mammal reptile] CxUniverse]]]
    (is (true? (v/ask? kb (list 'partitionedByType w c) ctx)))
    (doseq [m members]
      (is (true? (v/genl? kb m w ctx)) (str m " is under " w)))
    (doseq [a members, b members :when (neg? (compare a b))]
      (is (true? (v/disjoint? kb a b ctx)) (str a " and " b " are disjoint")))))

(tu/deftest-kb type-type-by-order-separates-fixed-order-type
  (is (true? (v/ask? kb '(separatedByType fixed_order_type type_type_by_order) 'CxUniverse))))

(tu/deftest-kb the-shipped-order-types-are-under-fixed-order-type-at-monotonic
  ;; The three type_type_by_order memberships are :monotonic, so the edge the generator
  ;; draws from each is :monotonic, and no premise states it.
  (doseq [o '[type metatype meta_metatype]]
    (let [s (list 'genl o 'fixed_order_type)
          sx (v/sentexes-matching kb s 'CxUniverse)]
      (is (seq sx) (pr-str s))
      (is (not-any? #(v/premise? kb (:id %)) sx) (str (pr-str s) " is not stated"))
      (is (some #(= :monotonic (v/defeat-class kb (:id %))) sx) (str (pr-str s) " is :monotonic")))))

(tu/deftest-kb diachronic-disjointness-is-stated-not-to-imply-disjointness
  (is (true? (v/ask? kb '(not (genl diachronicallyDisjoint disjoint)) 'CxUniverse))))

;; ---- separatedByType and the disjoint_metatype definition ------------------

(defn- clashes-naming
  "The contradictions and conflicts the last settle left whose sides name one of `terms`."
  [kb terms]
  (filter (fn [c] (some #(some terms (flatten (seq (:sentence %)))) (:sides c)))
          (concat (v/contradictions kb) (v/conflicts kb))))

(defn- separated-by-type-setup!
  "Place types A and B under whole C, make them the two members of a metatype, and state
  `rel` (separatedByType or partitionedByType) of C and the metatype."
  [kb rel C classifier A B]
  (v/assert kb (list 'genl C 'tangible) 'CxUniverse)
  (v/assert kb (list 'metatype classifier) 'CxUniverse)
  (v/assert kb (list classifier A) 'CxUniverse)
  (v/assert kb (list classifier B) 'CxUniverse)
  (v/assert kb (list rel C classifier) 'CxUniverse))

(tu/deftest-kb the-disjoint-metatype-definition-is-an-inert-rule
  (let [h (v/handle-of kb '(set/inertRule
                            (implies (and (disjoint_metatype ?metatype) (?metatype ?type1)
                                          (?metatype ?type2) (different ?type1 ?type2))
                                     (disjoint ?type1 ?type2)))
                       'CxUniverse)]
    (is (some? h) "core.txt states the definition")
    (when h
      (is (v/believed? kb h))
      (is (= #{} (:engines (v/sentex kb h))) "and neither engine runs it")))
  (tu/with-terms [glorp_kind glorp snarf]
    (v/assert kb (list 'genl glorp 'tangible) 'CxUniverse)
    (v/assert kb (list 'genl snarf 'tangible) 'CxUniverse)
    (v/assert kb (list 'metatype glorp_kind) 'CxUniverse)
    (v/assert kb (list glorp_kind glorp) 'CxUniverse)
    (v/assert kb (list glorp_kind snarf) 'CxUniverse)
    (v/assert kb (list 'disjoint_metatype glorp_kind) 'CxUniverse)
    (is (true? (v/disjoint? kb glorp snarf 'CxUniverse)) "the clique is consulted")
    (is (empty? (concat (v/sentexes-matching kb (list 'disjoint glorp snarf) '?ctx)
                        (v/sentexes-matching kb (list 'disjoint snarf glorp) '?ctx)))
        "and the inert rule writes no disjoint per pair")))

(tu/deftest-kb the-separated-by-type-definition-is-three-running-rules
  (is (true? (v/ask? kb '(genlInverse separatedByType typeGenl) 'CxUniverse))
      "the typeGenl half is the genlInverse edge, not a rule")
  (doseq [rule ['(implies (separatedByType ?whole ?classifier)
                          (set/forwardRule (implies (?classifier ?part) (genl ?part ?whole))))
                '(set/forwardRule (implies (separatedByType ?whole ?classifier)
                                           (disjoint_metatype ?classifier)))]]
    (let [h (v/handle-of kb rule 'CxUniverse)]
      (is (some? h) (str "core.txt states " (pr-str rule)))
      (when h
        (is (v/believed? kb h))
        (is (seq (:engines (v/sentex kb h))) "and the rule runs"))))
  (is (not (v/handle-of kb '(set/forwardRule (implies (partitionedByType ?whole ?classifier)
                                                      (disjoint_metatype ?classifier)))
                        'CxUniverse))
      "partitionedByType states no copy of the rule; it reads the separatedByType one")
  (let [h (v/handle-of kb '(implies (and (typeGenl ?classifier ?whole)
                                         (disjoint_metatype ?classifier))
                                    (separatedByType ?whole ?classifier))
                       'CxUniverse)]
    (is (or (nil? h) (= #{} (:engines (v/sentex kb h))))
        "no running converse: a stated typeGenl places nothing, so it concludes no separation")))

(tu/deftest-kb the-typeGenl-meaning-and-the-separation-converse-are-inert-rules
  (doseq [rule ['(set/inertRule (implies (and (typeGenl ?classifier ?genl) (?classifier ?t))
                                         (genl ?t ?genl)))
                '(set/inertRule (implies (and (typeGenl ?classifier ?whole)
                                              (disjoint_metatype ?classifier))
                                         (separatedByType ?whole ?classifier)))]]
    (let [h (v/handle-of kb rule 'CxUniverse)]
      (is (some? h) (str "core.txt states " (pr-str rule)))
      (when h
        (is (v/believed? kb h))
        (is (= #{} (:engines (v/sentex kb h))) "and neither engine runs it"))))
  (is (not (v/genl? kb 'folk_species 'at_least_metatype 'CxUniverse))
      "no species is placed under at_least_metatype")
  (is (true? (v/ask? kb '(typeGenl disjoint_metatype unary_predicate) 'CxUniverse))
      "a disjoint_metatype's members are types")
  (is (not-any? #(v/premise? kb (:id %))
                (v/sentexes-matching kb '(typeGenl disjoint_metatype unary_predicate) '?ctx))
      "carried down genl from at_least_metatype, not stated")
  (tu/with-terms [stuff_whole stuff_kind wet dry]
    (v/assert kb (list 'genl stuff_whole 'tangible) 'CxUniverse)
    (v/assert kb (list 'metatype stuff_kind) 'CxUniverse)
    (v/assert kb (list stuff_kind wet) 'CxUniverse)
    (v/assert kb (list 'typeGenl stuff_kind stuff_whole) 'CxUniverse)
    (v/assert kb (list 'disjoint_metatype stuff_kind) 'CxUniverse)
    (is (not (v/genl? kb wet stuff_whole 'CxUniverse)) "a stated typeGenl places nothing")
    (is (not (v/ask? kb (list 'separatedByType stuff_whole stuff_kind) 'CxUniverse))
        "and with the clique mark it concludes no separation")))

(tu/deftest-kb a-classifier-separating-a-whole-places-and-separates-its-members
  (tu/with-terms [stuff_whole stuff_kind wet dry]
    (separated-by-type-setup! kb 'separatedByType stuff_whole stuff_kind wet dry)
    (is (true? (v/genl? kb wet stuff_whole 'CxUniverse)))
    (is (true? (v/genl? kb dry stuff_whole 'CxUniverse)))
    (is (true? (v/disjoint? kb wet dry 'CxUniverse)) "the separation reads the derived clique mark")
    (is (true? (v/ask? kb (list 'disjoint_metatype stuff_kind) 'CxUniverse)))
    (is (true? (v/ask? kb (list 'typeGenl stuff_kind stuff_whole) 'CxUniverse))
        "the typeGenl half is derived")
    (is (empty? (forced-conclusions-naming kb #{wet dry})))))

(tu/deftest-kb a-separation-stated-in-a-data-context-holds-there-and-not-in-a-sibling
  (tu/with-terms [stuff_whole stuff_kind wet dry CxStuffA CxStuffB]
    (doseq [cx [CxStuffA CxStuffB]] (v/assert kb (list 'genlCx cx 'CxWell) 'CxUniverse))
    (doseq [t [stuff_whole wet dry]] (v/assert kb (list 'genl t 'tangible) 'CxUniverse))
    (v/assert kb (list 'metatype stuff_kind) CxStuffA)
    (v/assert kb (list stuff_kind wet) CxStuffA)
    (v/assert kb (list stuff_kind dry) CxStuffA)
    (v/assert kb (list 'separatedByType stuff_whole stuff_kind) CxStuffA)
    (testing "the context stating the separation reads its conclusions"
      (is (true? (v/ask? kb (list 'disjoint_metatype stuff_kind) CxStuffA)))
      (is (true? (v/ask? kb (list 'typeGenl stuff_kind stuff_whole) CxStuffA)))
      (is (true? (v/genl? kb wet stuff_whole CxStuffA)))
      (is (true? (v/genl? kb dry stuff_whole CxStuffA)))
      (is (true? (v/disjoint? kb wet dry CxStuffA))))
    (testing "a sibling context that does not see it reads no separation"
      (is (not (true? (v/ask? kb (list 'disjoint_metatype stuff_kind) CxStuffB))))
      (is (not (true? (v/genl? kb wet stuff_whole CxStuffB))))
      (is (not (true? (v/disjoint? kb wet dry CxStuffB)))))))

(tu/deftest-kb the-shipped-plant-classes-are-a-separation-of-plant
  (is (true? (v/ask? kb '(separatedByType plant plant_class) 'CxUniverse)))
  (is (true? (v/genl? kb 'tree 'plant 'CxUniverse)) "a plant_class member is under plant")
  (testing "the typeGenl and the clique mark are concluded from the separation, not stated"
    (doseq [s ['(typeGenl plant_class plant) '(disjoint_metatype plant_class)]]
      (is (true? (v/ask? kb s 'CxUniverse)) (pr-str s))
      (is (not-any? #(v/premise? kb (:id %)) (v/sentexes-matching kb s '?ctx))
          (str (pr-str s) " is not stated"))))
  (testing "a restated classifier's typeGenl is answered through the genlInverse edge, so predAllSpecified reads it"
    (doseq [s ['(typeGenl folk_species organism) '(typeGenl relation_kind binary_predicate)]]
      (is (true? (v/ask? kb s 'CxUniverse)) (pr-str s))
      (is (not-any? #(v/premise? kb (:id %)) (v/sentexes-matching kb s 'CxUniverse))
          (str (pr-str s) " is not stated")))
    (is (= {:status :audited :violations #{}}
           (v/specified-violations kb 'typeGenl 'at_least_metatype 'CxUniverse))))
  (testing "the generator stores a folk species' edge to organism, which no premise states"
    (let [sx (v/sentexes-matching kb '(genl oak organism) 'CxUniverse)]
      (is (seq sx))
      (is (not-any? #(v/premise? kb (:id %)) sx)))))

;; (typeGenl disjoint_metatype time_invariant_relation) states a condition
;; disjoint_metatype's time invariance needs, and the rule stating typeGenl's meaning is
;; inert (vaelii#362).  So this test checks the starter KB in CxUniverse, and reports a
;; member of a marked classifier that is no kind.
(tu/deftest-kb every-member-of-a-marked-classifier-is-time-invariant
  (is (true? (v/ask? kb '(typeGenl disjoint_metatype time_invariant_relation) 'CxUniverse)))
  (let [cls (distinct (map #(get % '?c) (v/ask kb '(disjoint_metatype ?c) 'CxUniverse)))]
    (is (seq cls))
    (doseq [c cls
            m (distinct (map #(get % '?m) (v/ask kb (list c '?m) 'CxUniverse)))]
      (is (true? (v/ask? kb (list 'time_invariant_relation m) 'CxUniverse))
          (str m ", a member of " c)))))

;; (genl disjoint_metatype eternal_predicate) concludes each marked classifier eternal, and
;; (genl eternal_predicate time_invariant_relation) carries the mark to time invariance.
;; The five partition classifiers reach disjoint_metatype through the longest path:
;; partitionedByType, its genl edge to separatedByType, and the rule concluding the mark.
(tu/deftest-kb the-nine-classifier-rigidity-marks-are-derived-monotonic
  (doseq [c '[origin_type relation_kind type_type_by_order spatiality_type temporality_type
              folk_species invertebrate_class plant_class vertebrate_class]]
    (testing (str c)
      (is (true? (v/ask? kb (list 'disjoint_metatype c) 'CxUniverse)))
      (is (true? (v/ask? kb (list 'time_invariant_relation c) 'CxUniverse)))
      (is (not-any? #(v/premise? kb (:id %))
                    (v/sentexes-matching kb (list 'time_invariant_relation c) '?ctx))
          "no premise states the time_invariant_relation mark")
      (let [h (v/handle-of kb (list 'eternal_predicate c) 'CxUniverse)]
        (is h "the eternal_predicate mark is stored in CxUniverse")
        (when h
          (is (= :monotonic (v/defeat-class kb h)))
          (is (not (v/premise? kb h)) "derived, not stated"))))))

(tu/deftest-kb a-separation-of-a-time-agnostic-whole-claims-no-time-invariance
  ;; food is time-agnostic: some food could stop being food and go on existing, and some
  ;; could not.  A separation claims no coverage, so its whole need only be possibly
  ;; time-invariant.
  ;; The possibly-time-invariant mark holds without the separation; the
  ;; no-time-invariant-mark and no-clash checks are what the separation must pass.
  (tu/with-terms [snack_kind food_kind_a food_kind_b]
    (v/assert kb (list 'metatype snack_kind) 'CxUniverse)
    (v/assert kb (list snack_kind food_kind_a) 'CxUniverse)
    (v/assert kb (list snack_kind food_kind_b) 'CxUniverse)
    (v/assert kb (list 'separatedByType 'food snack_kind) 'CxUniverse)
    (testing "the separation places and separates the members"
      (is (true? (v/genl? kb food_kind_a 'food 'CxUniverse)))
      (is (true? (v/genl? kb food_kind_b 'food 'CxUniverse)))
      (is (true? (v/disjoint? kb food_kind_a food_kind_b 'CxUniverse)))
      (is (true? (v/ask? kb (list 'eternal_predicate snack_kind) 'CxUniverse))))
    (testing "the whole is possibly time-invariant and not concluded time-invariant"
      (is (true? (v/ask? kb '(possibly_time_invariant_relation food) 'CxUniverse)))
      (is (true? (v/ask? kb '(time_agnostic_relation food) 'CxUniverse)))
      (is (not (true? (v/ask? kb '(time_invariant_relation food) 'CxUniverse)))))
    (testing "nothing clashes"
      (is (empty? (clashes-naming kb #{snack_kind food_kind_a food_kind_b 'food})))
      (is (empty? (forced-conclusions-naming kb #{snack_kind food_kind_a food_kind_b}))))))

(tu/deftest-kb the-substance-classes-separate-only-the-pairs-that-hold
  (testing "a phase is kept apart from another at one time, not at any time, and the KB states the overlap"
    (doseq [[a b] '[[gas liquid] [gas plasma] [gas solid] [liquid plasma] [liquid solid]
                    [plasma solid]]]
      (is (true? (v/ask? kb (list 'diachronicallyDisjoint a b) 'CxUniverse)) (str a " " b))
      (is (true? (v/ask? kb (list 'orthogonal a b) 'CxUniverse)) (str a " " b " orthogonal"))
      (is (not (v/disjoint? kb a b 'CxUniverse)) (str a " and " b " are not disjoint"))))
  (testing "every phase but plasma has a stone member, and the KB states each overlap with its witness"
    (is (not (true? (v/ask? kb '(typeOrthogonal stuff_type_by_state_of_matter stone) 'CxUniverse)))
        "no classifier-level line covers stone, since plasma is left open")
    (doseq [p '[solid liquid gas glass_stuff]]
      (is (true? (v/ask? kb (list 'orthogonal p 'stone) 'CxUniverse)) (str p " stone orthogonal"))
      (is (true? (v/ask? kb (list 'not (list 'diachronicallyDisjoint p 'stone)) 'CxUniverse))
          (str p " stone not diachronically disjoint"))
      (is (not (v/disjoint? kb p 'stone 'CxUniverse)) (str p " and stone are not disjoint"))))
  (testing "plasma and stone are left open: whether ionised native copper is still stone is the gray case of portion identity"
    (doseq [s '[(disjoint plasma stone) (not (disjoint plasma stone))
                (orthogonal plasma stone)
                (diachronicallyDisjoint plasma stone) (not (diachronicallyDisjoint plasma stone))]]
      (is (not (true? (v/ask? kb s 'CxUniverse))) (str s " is not concluded")))
    (is (not (v/disjoint? kb 'plasma 'stone 'CxUniverse)) "and the pair is not concluded disjoint")
    (doseq [s '[(not (genl stone plasma)) (not (genl plasma stone))]]
      (is (true? (v/ask? kb s 'CxUniverse)) (str s ", which holds whatever the open case is"))))
  (testing "every phase has a metal member, so the phase classifier is orthogonal to metal_stuff and the KB states each decline"
    (is (true? (v/ask? kb '(typeOrthogonal stuff_type_by_state_of_matter metal_stuff) 'CxUniverse)))
    (doseq [p '[solid liquid gas plasma glass_stuff]]
      (is (true? (v/ask? kb (list 'orthogonal p 'metal_stuff) 'CxUniverse)) (str p " metal_stuff orthogonal"))
      (is (true? (v/ask? kb (list 'not (list 'diachronicallyDisjoint p 'metal_stuff)) 'CxUniverse))
          (str p " metal_stuff not diachronically disjoint"))
      (is (not (v/disjoint? kb p 'metal_stuff 'CxUniverse)) (str p " and metal_stuff are not disjoint"))))
  (testing "obsidian, native copper, metallic glass and ball-milled wood each overlap two of stone, metal, wood and glass, the KB states or derives each overlap, and each is two at once"
    (doseq [[a b] '[[stone metal_stuff] [glass_stuff metal_stuff] [wood glass_stuff]]]
      (is (true? (v/ask? kb (list 'orthogonal a b) 'CxUniverse)) (str a " " b " orthogonal"))
      (is (not (v/disjoint? kb a b 'CxUniverse)) (str a " and " b " are not disjoint")))
    (doseq [[a b] '[[wood glass_stuff] [stone metal_stuff]]]
      (is (true? (v/ask? kb (list 'not (list 'diachronicallyDisjoint a b)) 'CxUniverse))
          (str a " " b " not diachronically disjoint"))))
  (testing "native mercury is mercury and stone at once, and no glassy mercury is known"
    (is (true? (v/ask? kb '(orthogonal mercury stone) 'CxUniverse)))
    (is (true? (v/ask? kb '(not (diachronicallyDisjoint mercury stone)) 'CxUniverse)))
    (is (not (v/disjoint? kb 'mercury 'stone 'CxUniverse)))
    (is (true? (v/disjoint? kb 'glass_stuff 'mercury 'CxUniverse))))
  (testing "mercury is no stuff_type_by_substance, and the KB concludes the negation"
    (is (true? (v/ask? kb '(not (stuff_type_by_substance mercury)) 'CxUniverse))))
  (testing "glass is a solid state, nested under solid, and no material"
    (is (true? (v/ask? kb '(stuff_type_by_state_of_matter glass_stuff) 'CxUniverse)))
    (is (true? (v/genl? kb 'glass_stuff 'solid 'CxUniverse)))
    (is (not (true? (v/ask? kb '(stuff_type_by_substance glass_stuff) 'CxUniverse))))
    (is (true? (v/ask? kb '(genl stuff_type_by_substance time_invariant_relation) 'CxUniverse))))
  (testing "wood is apart from the other two materials"
    (doseq [b '[metal_stuff stone]]
      (is (true? (v/disjoint? kb 'wood b 'CxUniverse)) (str "wood and " b))))
  (testing "neither substance classifier separates substance, and the KB states each decline"
    (doseq [c '[stuff_type_by_state_of_matter stuff_type_by_substance]]
      (is (not (v/ask? kb (list 'disjoint_metatype c) 'CxUniverse)) (pr-str c))
      (is (true? (v/ask? kb (list 'not (list 'separatedByType 'substance c)) 'CxUniverse))
          (pr-str c)))))

(tu/deftest-kb the-narrower-material-rule-concludes-mercurys-negation
  ;; A narrower material below a member of stuff_type_by_substance is no member.  The rule
  ;; runs forward, and over the shipped KB its one conclusion is the negation on mercury,
  ;; which abstract.txt records as a negativeExample of stuff_type_by_substance.
  (testing "the rule concludes the mercury negation, and the negativeExample records it"
    (is (true? (v/ask? kb '(negativeExample stuff_type_by_substance
                                            (Quote (stuff_type_by_substance mercury)))
                       'CxUniverse)))
    (let [h (v/handle-of kb '(not (stuff_type_by_substance mercury)) 'CxUniverse)]
      (is h)
      (is (seq (v/supporting-justifications kb h)) "a firing of the rule supports the negation")))
  (testing "a material below a member, stated later, is concluded no member"
    (tu/with-terms [ore_stuff]
      (v/assert kb (list 'genl ore_stuff 'stone) 'CxUniverse {:strength :monotonic})
      (is (true? (v/ask? kb (list 'not (list 'stuff_type_by_substance ore_stuff)) 'CxUniverse))))))

(tu/deftest-kb the-coverage-declines-are-stated
  (doseq [[w c] '[[plant plant_class] [binary_predicate relation_kind]]]
    (is (true? (v/ask? kb (list 'not (list 'partitionedByType w c)) 'CxUniverse)) (pr-str c)))
  (is (true? (v/ask? kb '(covering vertebrate amphibian bird fish mammal reptile) 'CxUniverse))))

(tu/deftest-kb a-partition-by-type-is-a-separation-by-type
  (is (true? (v/genl? kb 'partitionedByType 'separatedByType 'CxUniverse)))
  (is (not (v/genl? kb 'separatedByType 'partitionedByType 'CxUniverse))
      "a separation needn't cover the whole type")
  (is (true? (v/ask? kb '(not (genl separatedByType partitionedByType)) 'CxUniverse))
      "and the KB states the declined edge")
  (tu/with-terms [stuff_whole stuff_kind wet dry]
    (separated-by-type-setup! kb 'partitionedByType stuff_whole stuff_kind wet dry)
    (is (true? (v/ask? kb (list 'separatedByType stuff_whole stuff_kind) 'CxUniverse)))
    (is (true? (v/genl? kb wet stuff_whole 'CxUniverse)) "the separatedByType rules place it")
    (is (true? (v/disjoint? kb wet dry 'CxUniverse)) "and separate its members")))

(tu/deftest-kb an-individual-in-two-separated-members-is-a-clash
  (tu/with-terms [stuff_whole stuff_kind wet dry Puddle]
    (separated-by-type-setup! kb 'separatedByType stuff_whole stuff_kind wet dry)
    (v/assert kb (list wet Puddle) 'CxUniverse)
    (is (empty? (clashes-naming kb #{Puddle})) "one member is no clash")
    (v/assert kb (list dry Puddle) 'CxUniverse)
    (is (= [:disjoint] (mapv :kind (clashes-naming kb #{Puddle}))))))

(tu/deftest-kb a-separation-by-type-concludes-no-coverage
  ;; The witness for the missing coverage: wet and dry are disjoint subtypes of
  ;; stuff_whole, and Pebble, a known stuff_whole, is stated in neither.  The separation
  ;; still holds, and only a partition makes the same witness, Dune, a clash.
  (tu/with-terms [stuff_whole stuff_kind wet dry Pebble Dune]
    (separated-by-type-setup! kb 'separatedByType stuff_whole stuff_kind wet dry)
    (v/assert kb (list stuff_whole Pebble) 'CxUniverse)
    (testing "a whole instance with no member known is placed in none"
      (is (not (v/ask? kb (list wet Pebble) 'CxUniverse)))
      (is (not (v/ask? kb (list dry Pebble) 'CxUniverse))))
    (v/assert kb (list 'not (list wet Pebble)) 'CxUniverse)
    (testing "ruling out one member proves nothing of the other"
      (is (not (v/ask? kb (list dry Pebble) 'CxUniverse))))
    (v/assert kb (list 'not (list dry Pebble)) 'CxUniverse)
    (testing "a whole instance stated in neither member violates nothing"
      (is (empty? (clashes-naming kb #{Pebble})))
      (is (true? (v/disjoint? kb wet dry 'CxUniverse)) "and the members stay separated"))
    (testing "the control: the same witness under a partition is a clash"
      (tu/with-terms [grain_whole grain_kind fine coarse]
        (separated-by-type-setup! kb 'partitionedByType grain_whole grain_kind fine coarse)
        (v/assert kb (list 'partition grain_whole fine coarse) 'CxUniverse)
        (v/assert kb (list grain_whole Dune) 'CxUniverse)
        (v/assert kb (list 'not (list fine Dune)) 'CxUniverse)
        (v/assert kb (list 'not (list coarse Dune)) 'CxUniverse)
        (is (seq (clashes-naming kb #{Dune})))))))

;; ---- logical and quantitative -------------------------------------------------

(tu/deftest-kb logical-linguistic-and-quantitative-are-separated-under-nowhere-never
  (doseq [t '[logical linguistic quantitative]]
    (is (true? (v/genl? kb t 'nowhere_never 'CxUniverse))))
  (doseq [[a b] '[[logical linguistic] [logical quantitative] [linguistic quantitative]]]
    (is (true? (v/disjoint? kb a b 'CxUniverse))))
  (is (true? (v/genl? kb 'relation 'logical 'CxUniverse)))
  (is (not (v/genl? kb 'context 'logical 'CxUniverse))
      "a context is not below logical")
  (is (true? (v/genl? kb 'proposition 'logical 'CxUniverse)))
  (is (true? (v/genl? kb 'measure 'quantitative 'CxUniverse)))
  (doseq [t '[unit_of_measure physical_dimension sign_value]]
    (is (true? (v/genl? kb t 'quantitative 'CxUniverse))))
  (is (not (v/genl? kb 'quantity 'quantitative)) "a quantity is temporal and not quantitative"))

;; ---- the overlapping pairs declared orthogonal ---------------------------------

(tu/deftest-kb the-audited-overlapping-pairs-read-orthogonal
  (doseq [[a b] '[[made vertebrate] [made invertebrate] [made solid]
                  [animal mortal] [animal dead] [animal alive] [animal food]
                  [biological container] [literal wff_expression]]]
    (is (= :orthogonal (v/subsumption-status kb a b)) (str a " and " b " read orthogonal"))))

;; ---- implementationNote ------------------------------------------------------

(tu/deftest-kb an-implementation-note-is-a-sibling-of-comment
  (is (true? (v/ask? kb '(binary_predicate implementationNote) 'CxUniverse)))
  (is (true? (v/ask? kb '(termsRelated comment implementationNote) 'CxUniverse)))
  (is (not (v/genl? kb 'implementationNote 'comment)))
  (is (not (v/genl? kb 'comment 'implementationNote)))
  (doseq [t '[formula sentence non_atomic_term unrepresented_term symbol logical_constant]]
    (is (seq (v/sentexes-matching kb (list 'implementationNote t '?note) 'CxUniverse))
        (str t " carries an implementation note"))))

(tu/deftest-kb the-rules-stated-for-some-arities-name-the-issue-for-the-rest
  (doseq [t '[orthogonalMetatypes partitionedByType]]
    (let [notes (map (comp #(nth % 2) :sentence)
                     (v/sentexes-matching kb (list 'implementationNote t '?note) 'CxUniverse))]
      (is (some #(re-find #"github\.com/vaelii/vaelii/issues/\d+" %) notes)
          (str t " carries an implementation note naming its issue"))))
  (doseq [t '[typeOrthogonal spatiality_type temporality_type]]
    (let [notes (map (comp #(nth % 2) :sentence)
                     (v/sentexes-matching kb (list 'implementationNote t '?note) 'CxUniverse))]
      (is (some #(re-find #"issues/173" %) notes)
          (str t " names the order-dependence issue its workaround waits on")))))
