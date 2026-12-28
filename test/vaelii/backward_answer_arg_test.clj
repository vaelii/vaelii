;; SPDX-License-Identifier: SSPL-1.0
;; Copyright © 2026 Vaelii LLC and the Vaelii contributors.
(ns vaelii.backward-answer-arg-test
  "Argument checking is meant to draw a conclusion's types under set/forwardRule and
  set/lazyForwardRule, not under set/backwardRule or set/inertRule (docs/argtypes.md). One fixture per mode,
  each on a fresh KB, read from the stored datum before any query asks for the type."
  (:require [clojure.test :refer [is use-fixtures]]
            [vaelii.core :as v]
            [vaelii.test-util :as tu]))

(use-fixtures :each (tu/loaded tu/load-core!) (tu/neutral))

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

(defn- derived-type-stored?
  "Whether `(type_a X)` is stored and believed in `cx`, read without a query."
  [kb type_a X cx]
  (boolean (some->> (v/handle-of kb (list type_a X) cx) (v/believed? kb))))

(defn- check-rule-mode
  "Store the fixture and a `rule-kind` rule in a fresh context, then check that the
  conclusion draws `(type_a X)` exactly when `entails?`, and that `prove` answers the
  conclusion exactly when `answers?`. Where it does not, storing the
  fact itself must then entail it: the positive control, so an empty answer is the mode's
  and not a dead declaration's."
  [kb rule-kind entails? answers?]
  (tu/with-terms [srcPred fooPred type_a type_b type_top X Y CxProbe]
    (tu/with-entailing
      (declarations! kb {:srcPred srcPred :fooPred fooPred :type_a type_a :type_b type_b
                         :type_top type_top :X X :Y Y} CxProbe)
      (rule! kb rule-kind srcPred fooPred CxProbe)
      (let [clash #{(list type_a X) (list type_b X)}]
        (if entails?
          (do
            (is (derived-type-stored? kb type_a X CxProbe)
                "(type_a X) is derived before any query asks for it")
            (is (contains? (clash-sides kb) clash) "the two memberships are reported as a clash")
            (is (seq (v/prove kb (list type_a X) CxProbe)) "and a query answers (type_a X)")
            (is (= answers? (boolean (seq (v/prove kb (list fooPred X Y) CxProbe))))
                "prove answers the conclusion"))
          (do
            (is (not (derived-type-stored? kb type_a X CxProbe))
                "nothing derives (type_a X) from a conclusion no forward join reaches")
            (is (not (contains? (clash-sides kb) clash)) "no clash is reported")
            (is (= answers? (boolean (seq (v/prove kb (list fooPred X Y) CxProbe))))
                "a backward rule answers the conclusion; an inert one answers nothing")
            (v/assert kb (list fooPred X Y) CxProbe)
            (is (derived-type-stored? kb type_a X CxProbe) "storing (fooPred X Y) derives (type_a X)")
            (is (contains? (clash-sides kb) clash) "and the clash is reported")))))))

(tu/deftest-kb a-forward-rule-conclusion-entails-its-argument-type
  (check-rule-mode kb 'set/forwardRule true true))

;; Red until a forward join that proves a lazy-forward conclusion also draws its argument
;; entailment: https://github.com/vaelii/vaelii/issues/372
(tu/deftest-kb ^:red a-lazy-forward-rule-conclusion-entails-its-argument-type
  (check-rule-mode kb 'set/lazyForwardRule true true))

(tu/deftest-kb a-backward-rule-conclusion-draws-no-argument-type
  (check-rule-mode kb 'set/backwardRule false true))

(tu/deftest-kb an-inert-rule-conclusion-draws-no-argument-type
  (check-rule-mode kb 'set/inertRule false false))
