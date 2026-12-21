;; SPDX-License-Identifier: SSPL-1.0
;; Copyright © 2026 Vaelii LLC and the Vaelii contributors.
(ns vaelii.negate-test
  "A denial asks about the original claim on the other side."
  (:require [clojure.test :refer [deftest is use-fixtures]]
            [vaelii.core :as v]
            [vaelii.test-util :as tu]))

(use-fixtures :each (tu/neutral-fresh tu/fresh))

(deftest negate-flips-only-a-unary-not
  (is (= '(not (hungry Muffet)) (v/negate '(hungry Muffet))))
  (is (= '(hungry Muffet) (v/negate '(not (hungry Muffet)))))
  (is (= '(not (not a b)) (v/negate '(not a b)))))

(tu/deftest-kb denial-reads-the-positive-proof
  (tu/with-terms [hungry Muffet]
    (let [p (list hungry Muffet)
          h (v/assert kb p 'CxUniverse)
          r (v/argue kb (list 'not p) 'CxUniverse)]
      (is (= :false (:verdict r)))
      (is (= h (:root (:against-why r)))))))

(tu/deftest-kb denial-weighs-the-positive-proof-before-settle
  (tu/with-terms [hungry Muffet]
    (let [p (list hungry Muffet)
          n (list 'not p)]
      (v/with-deferred-settle kb
        (v/assert kb p 'CxUniverse {:strength :monotonic})
        (v/assert kb n 'CxUniverse {:strength :default})
        (is (= :false (:verdict (v/argue kb n 'CxUniverse))))))))
