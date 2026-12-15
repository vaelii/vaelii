;; SPDX-License-Identifier: SSPL-1.0
;; Copyright © 2026 Vaelii LLC and the Vaelii contributors.
(ns vaelii.arg-admission-test
  (:require [clojure.test :refer [is use-fixtures]]
            [vaelii.impl.nat-read :as nat-read]
            [vaelii.test-util :as tu]))

(def ^:private U 'CxUniverse)

(use-fixtures :once (tu/loaded tu/load-starter!))

(tu/deftest-kb an-application-is-admitted-by-its-result-type
  (let [genetic (nat-read/arg-admits-fn kb 'GeneticKinFn U)
        chosen  (nat-read/arg-admits-fn kb 'ChosenKinFn U)]
    (is (true? (genetic 'childOf 0)))
    (is (false? (genetic '(ChosenKinFn childOf) 0)))
    (is (false? (genetic '(GeneticKinFn childOf) 0)))
    (is (true? (chosen 'childOf 0)))
    (is (false? (chosen '(ChosenKinFn childOf) 0)))
    (is (false? (chosen '(GeneticKinFn childOf) 0)))))

(tu/deftest-kb a-term-holding-no-type-the-declaration-separates-is-admitted
  (let [admits? (nat-read/arg-admits-fn kb 'GeneticKinFn U)]
    (is (true? (admits? 'Rex 0)))
    (is (true? (admits? 'Fido 0)))
    (is (true? (admits? 'Tom 0)))))
