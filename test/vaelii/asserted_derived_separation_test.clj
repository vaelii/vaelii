;; SPDX-License-Identifier: SSPL-1.0
;; Copyright © 2026 Vaelii LLC and the Vaelii contributors.
(ns vaelii.asserted-derived-separation-test
  "A believed separation is treated the same whether it is stated or derived. In CxTop,
  `(genl type_a type_c)` and `(disjoint type_c type_b)` derive `(disjoint type_a type_b)`
  through `genl` (taxonomy.md, \"Disjointness\"). CxBelow sits under CxTop and states
  `(not (disjoint type_a type_b))`. Everything is `:monotonic`, so the denial meets the
  separation as two monotonic beliefs that cannot both hold, and `conflicts` reports the
  pair.

  The control states the separation and is green. The `^:red` tests derive it instead,
  in both arrival orders, and support it both ways at once: today a derived separation
  is answered by `ask?` in CxBelow beside the believed denial, and no conflict is
  reported. Conflict detection should not depend on how the separation is supported;
  only explanations and retraction should."
  (:require [clojure.test :refer [is testing use-fixtures]]
            [vaelii.core :as v]
            [vaelii.test-util :as tu]))

(use-fixtures :once (tu/loaded tu/load-core!))
(use-fixtures :each (tu/neutral))

(def ^:private mono {:strength :monotonic})

(defn- conflicted
  "Every handle some reported conflict names, so a failure prints a set and not the KB."
  [kb]
  (into #{} (mapcat :nogood) (v/conflicts kb)))

(defn- below!
  "Place `below` under `top`, monotonic."
  [kb below top]
  (v/assert kb (list 'genlCx below top) 'CxUniverse mono))

(defn- derive-separation!
  "Assert the two edges that derive `(disjoint a b)` in `cx`; return `[genl-h disjoint-h]`."
  [kb a b c cx]
  [(v/assert kb (list 'genl a c) cx mono)
   (v/assert kb (list 'disjoint c b) cx mono)])

(defn- deny!
  "Assert the monotonic denial of `(disjoint a b)` in `cx`; return its handle."
  [kb a b cx]
  (v/assert kb (list 'not (list 'disjoint a b)) cx mono))

(tu/deftest-kb a-denial-below-a-stated-separation-is-a-conflict
  "Control, the asserted side of the invariant: a stated monotonic separation and a
  monotonic denial of it below are reported as a conflict."
  (tu/with-terms [type_a type_b CxTop CxBelow]
    (below! kb CxBelow CxTop)
    (let [s (v/assert kb (list 'disjoint type_a type_b) CxTop mono)
          d (deny! kb type_a type_b CxBelow)]
      (is (contains? (conflicted kb) d) "the denial is reported in a conflict")
      (is (some #{#{s d}} (map :nogood (v/conflicts kb)))
          "the conflict is the stated separation against the denial")
      (is (v/ask? kb (list 'disjoint type_a type_b) CxTop) "the separation holds in CxTop"))))

(tu/deftest-kb ^:red a-denial-asserted-before-a-separation-is-derived-is-a-conflict
  "The derived side of the invariant, denial first: the denial is stored, then the genl
  and disjoint edges arrive and derive the separation it denies. The result should match
  the stated control: a conflict naming the denial."
  (tu/with-terms [type_a type_b type_c CxTop CxBelow]
    (below! kb CxBelow CxTop)
    (let [d (deny! kb type_a type_b CxBelow)]
      (derive-separation! kb type_a type_b type_c CxTop)
      (is (v/ask? kb (list 'disjoint type_a type_b) CxBelow)
          "the separation is derived and answered in CxBelow")
      (is (contains? (conflicted kb) d)
          "the denial meets the derived separation and is reported in a conflict"))))

(tu/deftest-kb ^:red a-denial-asserted-after-a-separation-is-derived-is-a-conflict
  "The derived side of the invariant, derivation first: the genl and disjoint edges
  derive the separation, then the denial arrives. The result should match the stated
  control: a conflict naming the denial."
  (tu/with-terms [type_a type_b type_c CxTop CxBelow]
    (below! kb CxBelow CxTop)
    (derive-separation! kb type_a type_b type_c CxTop)
    (let [d (deny! kb type_a type_b CxBelow)]
      (is (v/ask? kb (list 'disjoint type_a type_b) CxBelow)
          "the separation is derived and answered in CxBelow")
      (is (contains? (conflicted kb) d)
          "the denial meets the derived separation and is reported in a conflict"))))

(tu/deftest-kb ^:red a-separation-both-stated-and-derived-stays-in-conflict-until-its-last-support-goes
  "Both sides of the invariant at once: the separation is stated and also derived.
  Retracting the statement leaves the derivation, so the separation is still believed
  and the conflict should stay. Retracting the genl edge, the last independent support,
  should end the conflict and leave the denial believed. Support decides what keeps the
  separation believed, not whether a clash is reported."
  (tu/with-terms [type_a type_b type_c CxTop CxBelow]
    (below! kb CxBelow CxTop)
    (let [s        (v/assert kb (list 'disjoint type_a type_b) CxTop mono)
          [g _]    (derive-separation! kb type_a type_b type_c CxTop)
          d        (deny! kb type_a type_b CxBelow)]
      (testing "stated and derived"
        (is (contains? (conflicted kb) d) "the denial is reported in a conflict"))
      (testing "the statement retracted, the derivation left"
        (v/retract! kb s)
        (is (v/ask? kb (list 'disjoint type_a type_b) CxTop)
            "the separation is still believed through genl")
        (is (contains? (conflicted kb) d)
            "the denial is still reported in a conflict with the derived separation"))
      (testing "the last independent support retracted"
        (v/retract! kb g)
        (is (not (v/ask? kb (list 'disjoint type_a type_b) CxTop))
            "with neither support, the separation is gone")
        (is (not (contains? (conflicted kb) d)) "no conflict names the denial")
        (is (v/believed? kb d) "the denial is believed")))))
