;; SPDX-License-Identifier: SSPL-1.0
;; Copyright © 2026 Vaelii LLC and the Vaelii contributors.
(ns vaelii.except-placement-cost-test
  "What hiding one fact costs while many contexts see it.  The fact supports several
  forward conclusions, and an `except` against the fact withdraws them.  The contexts below
  it state no except, so the number of supporter reads the `except` sets off must not
  depend on how many of them there are."
  (:require [clojure.test :refer [deftest is testing]]
            [vaelii.core :as v]
            [vaelii.impl.resolution :as res]
            [vaelii.impl.sentex :as sx]
            [vaelii.test-util :as tu]))

(def ^:private U 'CxUniverse)

(def ^:private affected '[dusty_item heavy_item boxed_item])
(def ^:private unaffected '[priced_item listed_item])

(defn- shop-kb
  "A KB where `(stocked_item X)` in CxShop concludes each of `affected`, `(ordered_item X)`
  concludes each of `unaffected`, and `readers` contexts see CxShop."
  [readers]
  (let [kb (tu/isolated-fresh)]
    (v/assert kb '(context CxShop) U)
    (doseq [t (concat '[stocked_item ordered_item] affected unaffected)]
      (v/assert kb (list 'unary_predicate t) U))
    (doseq [[from tos] [['stocked_item affected] ['ordered_item unaffected]], to tos]
      (v/assert-rule kb [(list from '?x)] (list to '?x) 'CxShop {:direction :forward}))
    (dotimes [i readers]
      (let [cx (symbol (str "CxShelf" i))]
        (v/assert kb (list 'context cx) U)
        (v/assert kb (list 'genlCx cx 'CxShop) U)))
    kb))

(defn- hide-and-count
  "State both facts of `item`, hide the first, and answer `[supporter-reads believed]`: the
  `supporter-visible?` calls the `except` set off, and the conclusions CxShop believes
  after it."
  [kb item]
  (v/assert kb (list 'ordered_item item) 'CxShop)
  (let [fact  (v/assert kb (list 'stocked_item item) 'CxShop)
        every (into affected unaffected)
        held  #(set (filter (fn [t] (v/ask? kb (list t item) 'CxShop)) every))
        reads (atom 0)
        real  res/supporter-visible?]
    (is (= (set every) (held)) "every conclusion is believed before the except")
    (with-redefs [res/supporter-visible? (fn [& args] (swap! reads inc) (apply real args))]
      (v/assert kb (list 'except (sx/sentex-handle fact)) 'CxShop {:strength :default}))
    [@reads (held)]))

(deftest an-except-withdraws-only-the-conclusions-of-its-target
  (doseq [readers [1 20]]
    (testing (str readers " contexts below")
      (is (= (set unaffected) (second (hide-and-count (shop-kb readers) 'ItemA)))))))

(deftest ^:red an-except-reads-its-supporter-no-more-often-with-more-contexts-below
  (let [[few] (hide-and-count (shop-kb 1) 'ItemA)
        [many] (hide-and-count (shop-kb 20) 'ItemA)]
    (is (pos? few) "the except reaches the placement this counts")
    (is (= few many)
        "contexts that state no except add no supporter read")))
