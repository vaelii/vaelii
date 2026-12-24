;; SPDX-License-Identifier: SSPL-1.0
;; Copyright © 2026 Vaelii LLC and the Vaelii contributors.
(ns vaelii.backward-answer-arg-test
  "A believed fact is treated the same whether it is asserted or derived, including what
  its argument declarations make of it. `(arg fooPred 1 type_a)` is declared,
  `type_a` and `type_b` are disjoint, and `X` is a `type_b`. Under the shipped (entailing)
  reading of `arg` (argtypes.md), `try-assert` refuses `(fooPred X Y)` as `:arg-type`;
  plain `assert` stores it believed, derives `(type_a X)` from the declaration, and the
  separation reports `(type_a X)` against `(type_b X)`. A forward rule concluding the
  fact does the same.

  A backward rule concluding the same fact answers `prove` with it, but the answer
  entails nothing: `(type_a X)` is not provable and no clash is reported. The `^:red`
  test asks that a backward answer carry its argument entailment as the stored fact
  does. Under the constraint-only reading both paths already agree (the fact is held
  inert and the backward answer is withheld); backward_test covers that."
  (:require [clojure.test :refer [is use-fixtures]]
            [vaelii.core :as v]
            [vaelii.test-util :as tu]))

(use-fixtures :once (tu/loaded tu/load-core!))
(use-fixtures :each (tu/neutral))

(defn- declarations!
  "Store the shared fixture in `cx`: `fooPred` takes a `type_a` first argument,
  `type_a` and `type_b` are disjoint, `X` is a `type_b`, and `(srcPred X Y)` holds."
  [kb {:keys [srcPred fooPred type_a type_b type_top X Y]} cx]
  (doseq [s [(list 'genl type_top 'thing)
             (list 'genl type_a type_top)
             (list 'genl type_b type_top)
             (list 'disjoint type_a type_b)
             (list 'binary_predicate srcPred)
             (list 'binary_predicate fooPred)
             (list 'arg fooPred 1 type_a)
             (list type_b X)
             (list srcPred X Y)]]
    (v/assert kb s cx)))

(defn- rule!
  "Store `(rule-kind (implies (srcPred ?x ?y) (fooPred ?x ?y)))` in `cx`."
  [kb rule-kind srcPred fooPred cx]
  (v/assert kb (list rule-kind (list 'implies (list srcPred '?x '?y) (list fooPred '?x '?y))) cx))

(defn- clash-sides
  "The sentences of each reported dilemma, as sets."
  [kb]
  (set (map #(into #{} (map :sentence) (:sides %)) (v/contradictions kb))))

(defn- refusal
  "`try-assert`'s refusal of `s` in `cx` as `[type violation]`, or `:stored`."
  [kb s cx]
  (try (v/try-assert kb s cx) :stored
       (catch clojure.lang.ExceptionInfo e [(:type (ex-data e)) (:violation (ex-data e))])))

(tu/deftest-kb try-assert-refuses-a-fact-whose-argument-is-of-a-disjoint-type
  "Control, the asserted side of the invariant: the refusing entry point refuses the
  wrongly typed fact as `:arg-type`."
  (tu/with-terms [srcPred fooPred type_a type_b type_top X Y CxProbe]
    (tu/with-entailing
      (declarations! kb {:srcPred srcPred :fooPred fooPred :type_a type_a :type_b type_b
                         :type_top type_top :X X :Y Y} CxProbe)
      (is (= [:definitional-clash :arg-type] (refusal kb (list fooPred X Y) CxProbe)))
      (is (nil? (v/handle-of kb (list fooPred X Y) CxProbe)) "nothing is stored"))))

(tu/deftest-kb an-asserted-fact-entails-its-argument-type-and-the-separation-is-reported
  "Control, the asserted side of the invariant: plain `assert` stores the fact, derives
  `(type_a X)` from the declaration, and reports it against `(type_b X)`."
  (tu/with-terms [srcPred fooPred type_a type_b type_top X Y CxProbe]
    (tu/with-entailing
      (declarations! kb {:srcPred srcPred :fooPred fooPred :type_a type_a :type_b type_b
                         :type_top type_top :X X :Y Y} CxProbe)
      (let [h (v/assert kb (list fooPred X Y) CxProbe)]
        (is (v/believed? kb h) "the fact is believed")
        (is (seq (v/prove kb (list type_a X) CxProbe)) "(type_a X) follows from the declaration")
        (is (contains? (clash-sides kb) #{(list type_a X) (list type_b X)})
            "the two memberships are reported as a clash")))))

(tu/deftest-kb a-forward-derived-fact-entails-its-argument-type-and-the-separation-is-reported
  "The derived side of the invariant, forward: a forward rule's conclusion behaves as
  the asserted fact does."
  (tu/with-terms [srcPred fooPred type_a type_b type_top X Y CxProbe]
    (tu/with-entailing
      (declarations! kb {:srcPred srcPred :fooPred fooPred :type_a type_a :type_b type_b
                         :type_top type_top :X X :Y Y} CxProbe)
      (rule! kb 'set/forwardRule srcPred fooPred CxProbe)
      (is (some->> (v/handle-of kb (list fooPred X Y) CxProbe) (v/believed? kb))
          "the conclusion is stored and believed")
      (is (seq (v/prove kb (list type_a X) CxProbe)) "(type_a X) follows from the declaration")
      (is (contains? (clash-sides kb) #{(list type_a X) (list type_b X)})
          "the two memberships are reported as a clash"))))

(tu/deftest-kb ^:red a-backward-derived-fact-entails-its-argument-type
  "The derived side of the invariant, backward: `prove` answers the fact through a
  backward rule, so its argument declaration should yield `(type_a X)` as the asserted
  and forward-derived fact does. Today the answer is given and nothing follows from it."
  (tu/with-terms [srcPred fooPred type_a type_b type_top X Y CxProbe]
    (tu/with-entailing
      (declarations! kb {:srcPred srcPred :fooPred fooPred :type_a type_a :type_b type_b
                         :type_top type_top :X X :Y Y} CxProbe)
      (rule! kb 'set/backwardRule srcPred fooPred CxProbe)
      (is (= [{}] (v/prove kb (list fooPred X Y) CxProbe)) "the backward rule answers the fact")
      (is (seq (v/prove kb (list type_a X) CxProbe))
          "(type_a X) follows from the declaration, as it does for the asserted fact")
      (is (true? (v/ask? kb (list type_a X) CxProbe)) "and ask? answers it"))))

(tu/deftest-kb ^:red a-backward-derivable-fact-entails-its-argument-type-before-any-query
  "The same as the backward case, but `(type_a X)` is asked first, on a KB where nothing
  has asked for the fact. A pass here and a failure in the case above would mean answering
  a query does not write the fact back; a failure in both means the type is not inferred
  through a backward-derivable fact at all."
  (tu/with-terms [srcPred fooPred type_a type_b type_top X Y CxProbe]
    (tu/with-entailing
      (declarations! kb {:srcPred srcPred :fooPred fooPred :type_a type_a :type_b type_b
                         :type_top type_top :X X :Y Y} CxProbe)
      (rule! kb 'set/backwardRule srcPred fooPred CxProbe)
      (is (seq (v/prove kb (list type_a X) CxProbe))
          "(type_a X) follows from the declaration through the backward-derivable fact")
      (is (= [{}] (v/prove kb (list fooPred X Y) CxProbe)) "the backward rule answers the fact"))))
