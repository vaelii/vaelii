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

(defn- believed
  "The conclusions of `affected` and `unaffected` that `cx` believes of `item`."
  [kb item cx]
  (set (filter #(v/ask? kb (list % item) cx) (into affected unaffected))))

(defn- believed-everywhere
  "`believed` of `item` in CxShop and in each of its `readers` shelves, by context."
  [kb item readers]
  (into {} (map (juxt identity #(believed kb item %)))
        (cons 'CxShop (map #(symbol (str "CxShelf" %)) (range readers)))))

(defn- hide-and-count
  "State both facts of `item`, hide the first, and answer `[supporter-reads except-handle]`:
  the `supporter-visible?` calls the `except` set off, and the handle of the `except`."
  [kb item]
  (v/assert kb (list 'ordered_item item) 'CxShop)
  (let [fact  (v/assert kb (list 'stocked_item item) 'CxShop)
        reads (atom 0)
        real  res/supporter-visible?]
    (is (= (set (into affected unaffected)) (believed kb item 'CxShop))
        "every conclusion is believed before the except")
    (with-redefs [res/supporter-visible? (fn [& args] (swap! reads inc) (apply real args))]
      (let [hidden (v/assert kb (list 'except (sx/sentex-handle fact)) 'CxShop
                             {:strength :default})]
        [@reads hidden]))))

(deftest an-except-withdraws-only-the-conclusions-of-its-target
  (doseq [readers [1 20]]
    (testing (str readers " contexts below")
      (let [kb (shop-kb readers)]
        (hide-and-count kb 'ItemA)
        (doseq [[cx held] (believed-everywhere kb 'ItemA readers)]
          (is (= (set unaffected) held) (str cx)))))))

(deftest a-context-with-its-own-support-keeps-a-conclusion-the-except-withdraws-elsewhere
  ;; CxShelf19 alone has a second rule for dusty_item, so its answer differs from CxShop's.
  (let [kb    (shop-kb 20)
        every (set (into affected unaffected))
        check (fn [shelf-19 elsewhere note]
                (doseq [[cx held] (believed-everywhere kb 'ItemA 20)]
                  (is (= (if (= cx 'CxShelf19) shelf-19 elsewhere) held) (str note ", " cx))))]
    (v/assert kb '(unary_predicate returned_item) U)
    (v/assert-rule kb '[(returned_item ?x)] '(dusty_item ?x) 'CxShelf19 {:direction :forward})
    (let [returned   (v/assert kb '(returned_item ItemA) 'CxShelf19)
          [_ hidden] (hide-and-count kb 'ItemA)]
      (check (conj (set unaffected) 'dusty_item) (set unaffected) "hidden")
      (v/retract! kb returned)
      (check (set unaffected) (set unaffected) "local support withdrawn")
      (v/retract! kb hidden)
      (check every every "except withdrawn"))))

(deftest ^:red an-except-reads-its-supporter-no-more-often-with-more-contexts-below
  (let [[few] (hide-and-count (shop-kb 1) 'ItemA)
        [many] (hide-and-count (shop-kb 20) 'ItemA)]
    (is (pos? few) "the except reaches the placement this counts")
    (is (= few many)
        "contexts that state no except add no supporter read")))
