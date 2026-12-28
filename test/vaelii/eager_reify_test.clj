;; SPDX-License-Identifier: SSPL-1.0
;; Copyright © 2026 Vaelii LLC and the Vaelii contributors.
(ns vaelii.eager-reify-test
  "`eagerly_reifiable_function`: core.txt's general rule reifies an application of an
  eagerly reifiable function when (meetsArgConstraints ?function . ?args) holds.
  core.txt's unary meetsArgConstraints rule (see its implementationNote) concludes that
  literal only for a unary function's one position, read one arg declaration at a time
  and without argGenl. The `^:red` tests state the general reading."
  (:require [clojure.test :refer [is testing use-fixtures]]
            [vaelii.core :as v]
            [vaelii.test-util :as tu]))

(def ^:private U 'CxUniverse)

(defn- load-eager-fixture! [kb]
  (tu/load-starter! kb)
  (doseq [sentence '[(unary_predicate test_gadget)
                     (unary_predicate test_shiny_gadget)
                     (unary_predicate test_small_gadget)
                     (genl test_small_gadget test_gadget)
                     (test_gadget TestWidget)
                     (test_gadget TestSprocket)
                     (test_shiny_gadget TestSprocket)
                     (unary_function TestReadingFn)
                     (reifiable_function TestReadingFn)
                     (arg TestReadingFn 1 test_gadget)
                     (eagerly_reifiable_function TestReadingFn)
                     (unary_function TestShinyReadingFn)
                     (reifiable_function TestShinyReadingFn)
                     (arg TestShinyReadingFn 1 test_gadget)
                     (arg TestShinyReadingFn 1 test_shiny_gadget)
                     (eagerly_reifiable_function TestShinyReadingFn)
                     (binary_function TestPairReadingFn)
                     (reifiable_function TestPairReadingFn)
                     (arg TestPairReadingFn 1 test_gadget)
                     (arg TestPairReadingFn 2 test_shiny_gadget)
                     (eagerly_reifiable_function TestPairReadingFn)
                     (unary_function TestKindReadingFn)
                     (reifiable_function TestKindReadingFn)
                     (argGenl TestKindReadingFn 1 test_gadget)
                     (eagerly_reifiable_function TestKindReadingFn)]]
    (v/assert kb sentence U {:strength :monotonic}))
  kb)

(use-fixtures :once (tu/loaded load-eager-fixture!))
(use-fixtures :each (tu/neutral))

(tu/deftest-kb an-argument-meeting-the-constraint-has-its-application-reified
  (is (true? (v/ask? kb '(reify (TestReadingFn TestWidget)) U)))
  (is (empty? (v/prove kb '(comment (TestReadingFn TestWidget) ?c) U))
      "reification writes no comment onto the reified term")
  (is (not (v/ask? kb '(reify (TestReadingFn TestReadingFn)) U)))
  (is (empty? (v/contradictions kb))))

(tu/deftest-kb ^:red an-argument-meeting-one-of-two-constraints-is-not-reified
  ;; core.txt's unary meetsArgConstraints rule reads each arg declaration alone, so TestWidget passes.
  (is (true? (v/ask? kb '(reify (TestShinyReadingFn TestSprocket)) U)))
  (is (not (v/ask? kb '(reify (TestShinyReadingFn TestWidget)) U))))

(tu/deftest-kb ^:red a-binary-function-has-its-applications-reified
  ;; core.txt's unary meetsArgConstraints rule reads a unary function's one position only.
  (is (true? (v/ask? kb '(reify (TestPairReadingFn TestWidget TestSprocket)) U)))
  (is (not (v/ask? kb '(reify (TestPairReadingFn TestSprocket TestWidget)) U))))

(tu/deftest-kb ^:red an-argument-meeting-an-arg-genl-constraint-is-reified
  ;; core.txt's unary meetsArgConstraints rule ignores argGenl.
  (is (true? (v/ask? kb '(reify (TestKindReadingFn test_small_gadget)) U))))

(defn- assert-all! [kb sentences]
  (doseq [s sentences] (v/assert kb s U {:strength :monotonic})))

(tu/deftest-kb ^:red reifying-one-of-three-equal-terms-reifies-neither-other
  ;; Red: the equality closure carries a stated membership, reify's included, to every
  ;; equal name.  (StarFn Evening) keeps both sides of the check applications of StarFn.
  (assert-all! kb '[(unary_function StarFn)
                    (reifiable_function StarFn)
                    (unary_predicate test_bright)
                    (genl test_bright thing)
                    (equals (StarFn Morning) Venus)
                    (equals (StarFn Evening) Venus)
                    (test_bright (StarFn Morning))])
  (testing "the control: an ordinary property of (StarFn Morning) holds of each term equal to it"
    (is (true? (v/ask? kb '(test_bright (StarFn Evening)) U)))
    (is (true? (v/ask? kb '(test_bright Venus) U))))
  (testing "naming the three terms in the equalities reifies none of them"
    (doseq [t '[(StarFn Morning) (StarFn Evening) Venus]]
      (is (not (v/ask? kb (list 'reify t) U)) (str "(reify " (pr-str t) ") before the request"))))
  (assert-all! kb '[(reify (StarFn Morning))])
  (testing "a request to reify one term is about that term, and reifies neither term equal to it"
    (is (true? (v/ask? kb '(reify (StarFn Morning)) U)))
    (is (not (v/ask? kb '(reify (StarFn Evening)) U)))
    (is (not (v/ask? kb '(reify Venus) U))))
  (is (empty? (v/contradictions kb))))
