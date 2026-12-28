;; SPDX-License-Identifier: SSPL-1.0
;; Copyright © 2026 Vaelii LLC and the Vaelii contributors.
(ns vaelii.variadic-meta-test
  "Variadic classifier crossing and symmetry of predicate intersections."
  (:require [clojure.test :refer [is testing use-fixtures]]
            [vaelii.core :as v]
            [vaelii.test-util :as tu]))

(use-fixtures :once (tu/loaded tu/load-starter!))
(use-fixtures :each (tu/neutral))

(tu/deftest-kb every-metatype-position-crosses-every-other-position
  (doseq [width [2 3 4]
          declaration-first? [false true]]
    (tu/with-terms [first_kind second_kind third_kind fourth_kind
                    first_member second_member third_member fourth_member late_member]
      (let [classifiers (take width [first_kind second_kind third_kind fourth_kind])
            members (take width [first_member second_member third_member fourth_member])
            declaration (apply list 'orthogonalMetatypes classifiers)
            member-writes (fn []
                            (doseq [[classifier member] (map vector classifiers members)]
                              (v/assert kb (list 'genl member 'tangible) 'CxUniverse)
                              (v/assert kb (list 'metatype classifier) 'CxUniverse)
                              (v/assert kb (list 'forced_monotonic_predicate classifier) 'CxUniverse)
                              (v/assert kb (list classifier member) 'CxUniverse)))
            pairs (for [a members b members :when (not= a b)] [a b])]
        (testing (str width " classifiers, declaration first: " declaration-first?)
          (when-not declaration-first? (member-writes))
          (let [handle (v/assert kb declaration 'CxUniverse)]
            (when declaration-first? (member-writes))
            (doseq [[a b] pairs]
              (is (true? (v/ask? kb (list 'orthogonal a b) 'CxUniverse)) (str a " / " b)))
            (v/assert kb (list 'genl late_member 'tangible) 'CxUniverse)
            (v/assert kb (list (first classifiers) late_member) 'CxUniverse)
            (doseq [other (rest members)]
              (is (true? (v/ask? kb (list 'orthogonal late_member other) 'CxUniverse))))
            (is (not (v/ask? kb (list 'orthogonal late_member (first members)) 'CxUniverse))
                "two members of one classifier are not crossed")
            (v/retract! kb handle)
            (doseq [[a b] pairs]
              (is (not (v/ask? kb (list 'orthogonal a b) 'CxUniverse))))
            (doseq [other (rest members)]
              (is (not (v/ask? kb (list 'orthogonal late_member other) 'CxUniverse))))))))))

(tu/deftest-kb the-fold-withdraws-its-symmetry-support-when-a-parent-mark-is-lost
  (doseq [[combined parents]
          [['variadicCombinedTwo '[variadicParentA variadicParentB]]
           ['variadicCombinedThree '[variadicParentC variadicParentD variadicParentE]]
           ['variadicCombinedFour '[variadicParentF variadicParentG variadicParentH variadicParentI]]]]
    (testing (str combined " with literal mixed-case predicates")
      (doseq [predicate (cons combined parents)]
        (is (re-find #"[A-Z]" (name predicate)))
        (v/assert kb (list 'binary_predicate predicate) 'CxUniverse {:strength :monotonic}))
      (doseq [parent (butlast parents)]
        (v/assert kb (list 'symmetric parent) 'CxUniverse))
      (let [definition (v/assert kb (apply list 'intersection combined parents) 'CxUniverse
                                 {:strength :monotonic})
            symmetric? #(v/ask? kb (list 'symmetric combined) 'CxUniverse)]
        (is (not (symmetric?)) "an unmarked last parent supplies no positive symmetry support")
        (let [last-mark (v/assert kb (list 'symmetric (last parents)) 'CxUniverse)]
          (is (symmetric?))
          (v/retract! kb last-mark)
          (is (not (symmetric?))))
        (v/assert kb (list 'symmetric (last parents)) 'CxUniverse)
        (is (symmetric?))
        (v/retract! kb definition)
        (is (not (symmetric?)))))))

(tu/deftest-kb two-definitions-keep-independent-support-for-their-shared-tail
  (doseq [[result-a result-b head-a head-b tail reverse?]
          [['sharedResultA 'sharedResultB 'sharedHeadA 'sharedHeadB
            '[sharedTailA sharedTailB sharedTailC] false]
           ['reverseResultA 'reverseResultB 'reverseHeadA 'reverseHeadB
            '[reverseTailA reverseTailB reverseTailC] true]]]
    (let [parents {result-a (cons head-a tail) result-b (cons head-b tail)}
          [first-result second-result] (if reverse? [result-b result-a] [result-a result-b])
          suffix (apply list 'ListFn tail)
          symmetric? #(v/ask? kb (list 'symmetric %) 'CxUniverse)
          suffix? #(v/ask? kb (list % suffix) 'CxUniverse)
          define #(v/assert kb (apply list 'intersection % (parents %)) 'CxUniverse
                            {:strength :monotonic})]
      (doseq [predicate (concat [result-a result-b head-a head-b] tail)]
        (v/assert kb (list 'binary_predicate predicate) 'CxUniverse {:strength :monotonic}))
      (doseq [predicate (concat [head-a head-b] tail)]
        (v/assert kb (list 'symmetric predicate) 'CxUniverse))
      (let [first-definition (define first-result)]
        (is (true? (symmetric? first-result)))
        (let [second-definition (define second-result)]
          (is (true? (symmetric? second-result)))
          (doseq [result [result-a result-b]]
            (is (true? (v/ask? kb (apply list 'intersection result (parents result)) 'CxUniverse))))
          (v/retract! kb first-definition)
          (is (not (symmetric? first-result)))
          (is (true? (symmetric? second-result)))
          (is (true? (suffix? 'intersection_type_suffix)))
          (is (true? (suffix? 'symmetric_intersection_type_suffix)))
          (v/retract! kb second-definition)
          (is (not (symmetric? second-result)))
          (is (not (suffix? 'intersection_type_suffix)))
          (is (not (suffix? 'symmetric_intersection_type_suffix)))
          (doseq [result [result-a result-b]]
            (let [types (apply list 'ListFn (parents result))]
              (is (not (v/ask? kb (apply list 'intersection result (parents result)) 'CxUniverse)))
              (is (not (v/ask? kb (list 'intersection_type_suffix types) 'CxUniverse)))
              (is (not (v/ask? kb (list 'symmetric_intersection_type_suffix types) 'CxUniverse))))))))))

(tu/deftest-kb definition-helpers-stay-scoped-and-symmetry-installs-the-enforced-mark
  (let [context 'CxVariadicSymmetry
        sibling 'CxVariadicSibling
        combined 'scopedCombined
        parents '[scopedParentA scopedParentB scopedParentC scopedParentD]]
    (doseq [ctx [context sibling]]
      (v/assert kb (list 'context ctx) 'CxUniverse))
    (doseq [predicate (cons combined parents)]
      (v/assert kb (list 'binary_predicate predicate) 'CxUniverse {:strength :monotonic}))
    (doseq [parent parents]
      (v/assert kb (list 'symmetric parent) context))
    (let [definition (v/assert kb (apply list 'intersection combined parents) context
                               {:strength :monotonic})]
      (is (true? (v/ask? kb (list 'symmetric combined) context)))
      (is (true? (v/ask? kb (apply list 'intersection combined parents) context)))
      (is (true? (v/ask? kb (list 'intersection_type_suffix (apply list 'ListFn parents)) context)))
      (is (true? (v/ask? kb (list 'symmetric combined) 'CxUniverse))
          "symmetric is decontextualized, as for a directly stated mark")
      (is (true? (v/ask? kb (list 'symmetric combined) sibling)))
      (doseq [reader ['CxUniverse sibling]]
        (is (not (v/ask? kb (apply list 'intersection combined parents) reader)))
        (is (not (v/ask? kb (list 'intersection_type_suffix (apply list 'ListFn parents)) reader))))
      (let [forward (v/assert kb (list combined 'VariadicLeft 'VariadicRight) context)
            reverse (v/assert kb (list combined 'VariadicRight 'VariadicLeft) context)]
        (is (= forward reverse) "the derived mark canonicalizes the actual binary tuple"))
      (v/retract! kb definition)
      (is (not (v/ask? kb (list 'symmetric combined) context))))))

(tu/deftest-kb two-definitions-of-one-result-do-not-mix-their-parent-lists
  (let [combined 'multipleDefinitionResult
        first-parents '[multipleParentA multipleParentB multipleParentC multipleParentD]
        second-parents '[multipleParentE multipleParentF multipleParentG multipleParentH]
        symmetric? #(v/ask? kb (list 'symmetric combined) 'CxUniverse)]
    (doseq [predicate (cons combined (concat first-parents second-parents))]
      (v/assert kb (list 'binary_predicate predicate) 'CxUniverse {:strength :monotonic}))
    (doseq [parent (concat (butlast first-parents) (rest second-parents))]
      (v/assert kb (list 'symmetric parent) 'CxUniverse))
    (let [first-definition (v/assert kb (apply list 'intersection combined first-parents) 'CxUniverse
                                     {:strength :monotonic})]
      (v/assert kb (apply list 'intersection combined second-parents) 'CxUniverse {:strength :monotonic})
      (is (not (symmetric?)) "neither definition is complete")
      (v/assert kb (list 'symmetric (last first-parents)) 'CxUniverse)
      (is (true? (symmetric?)))
      (v/retract! kb first-definition)
      (is (not (symmetric?)) "the other definition still has an unmarked parent"))))

(tu/deftest-kb the-fold-vocabulary-has-declared-arity-and-a-place-in-the-taxonomy
  (let [report (v/kb-integrity kb
                               '#{intersection_type_suffix
                                  symmetric_intersection_type_suffix}
                               'CxUniverse
                               {:categories #{:not-under-thing :undeclared-term :implicit-arity-class}
                                :max-work nil :max-ms nil :max-results nil})]
    (is (= :audited (:status report)) (pr-str report))))

(tu/deftest-kb an-interior-parent-mark-is-required-even-with-both-ends-marked
  (let [combined 'interiorMarkResult
        parents '[interiorParentA interiorParentB interiorParentC interiorParentD]
        symmetric? #(v/ask? kb (list 'symmetric combined) 'CxUniverse)]
    (doseq [predicate (cons combined parents)]
      (v/assert kb (list 'binary_predicate predicate) 'CxUniverse {:strength :monotonic}))
    (doseq [parent ['interiorParentA 'interiorParentC 'interiorParentD]]
      (v/assert kb (list 'symmetric parent) 'CxUniverse))
    (v/assert kb (apply list 'intersection combined parents) 'CxUniverse {:strength :monotonic})
    (is (not (symmetric?)))
    (let [mark (v/assert kb '(symmetric interiorParentB) 'CxUniverse)]
      (is (true? (symmetric?)))
      (v/retract! kb mark)
      (is (not (symmetric?))))))

(tu/deftest-kb symmetry-accepts-both-binary-predicate-declarations-but-not-functions
  (let [parents '[guardParentA guardParentB guardParentC guardParentD]
        cases [['guardDeclared '[(binary_predicate guardDeclared)] true]
               ['guardSeparate '[(predicate guardSeparate) (arity guardSeparate 2)] true]
               ['guardUnknown '[(predicate guardUnknown)] false]
               ['guardFunction '[(function guardFunction) (arity guardFunction 2)] false]]]
    (doseq [parent parents]
      (v/assert kb (list 'symmetric parent) 'CxUniverse))
    (doseq [[combined declarations expected] cases]
      (doseq [declaration declarations]
        (v/assert kb declaration 'CxUniverse {:strength :monotonic}))
      (v/assert kb (apply list 'intersection combined parents) 'CxUniverse {:strength :monotonic})
      (let [cold (boolean (seq (v/sentexes-matching kb (list 'symmetric combined) 'CxUniverse)))]
        (is (= expected cold) (str combined " is stored before the first symmetry query")))
      (is (= expected (v/ask? kb (list 'symmetric combined) 'CxUniverse))))))

(tu/deftest-kb losing-either-separate-declaration-withdraws-symmetry
  (let [combined 'withdrawGuardResult
        parents '[withdrawParentA withdrawParentB withdrawParentC withdrawParentD]
        symmetric? #(v/ask? kb (list 'symmetric combined) 'CxUniverse)]
    (doseq [parent parents] (v/assert kb (list 'symmetric parent) 'CxUniverse))
    (let [predicate (v/assert kb (list 'predicate combined) 'CxUniverse {:strength :monotonic})
          arity (v/assert kb (list 'arity combined 2) 'CxUniverse {:strength :monotonic})]
      (v/assert kb (apply list 'intersection combined parents) 'CxUniverse {:strength :monotonic})
      (is (true? (symmetric?)))
      (v/retract! kb predicate)
      (is (not (symmetric?)))
      (v/assert kb (list 'predicate combined) 'CxUniverse {:strength :monotonic})
      (is (true? (symmetric?)))
      (v/retract! kb arity)
      (is (not (symmetric?)))
      (v/assert kb (list 'arity combined 2) 'CxUniverse {:strength :monotonic})
      (is (true? (symmetric?))))))

(tu/deftest-kb arity-copy-contradictions-still-have-runtime-diagnostics
  (doseq [[copy source output] [['chosenVersionOf 'chosenUnboundedSource 'chosenBinaryOutput]
                                ['geneticVersionOf 'geneticUnboundedSource 'geneticBinaryOutput]]]
    (v/assert kb (list 'unbounded_arity_predicate source) 'CxUniverse {:strength :monotonic})
    (v/assert kb (list 'binary_predicate output) 'CxUniverse {:strength :monotonic})
    (v/assert kb (list copy source output) 'CxUniverse {:strength :monotonic})
    (let [diagnostics (concat (v/conflicts kb) (v/contradictions kb))
          expected #{(list 'binary_predicate output) (list 'unbounded_arity_predicate output)}]
      (is (boolean (some #(and (= :disjoint (:kind %))
                               (= expected (set (map :sentence (:sides %)))))
                         diagnostics))
          (str copy " retains the contradictory output's diagnostic")))))
