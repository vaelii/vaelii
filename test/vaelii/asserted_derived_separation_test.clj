;; SPDX-License-Identifier: SSPL-1.0
;; Copyright © 2026 Vaelii LLC and the Vaelii contributors.
(ns vaelii.asserted-derived-separation-test
  "A believed separation is treated the same whether it is stated or derived (#371).
  In CxTop, `(genl type_a type_c)` and `(disjoint type_c type_b)` derive
  `(disjoint type_a type_b)`; CxBelow, under CxTop, states a monotonic
  `(not (disjoint type_a type_b))`. The control states the separation and `conflicts`
  reports the pair. The tests derive it instead, in both arrival orders and with
  both supports at once, and expect the same conflict."
  (:require [clojure.test :refer [is testing use-fixtures]]
            [vaelii.core :as v]
            [vaelii.impl.decide.negation :as neg]
            [vaelii.impl.types.reasoning :as reasoning]
            [vaelii.order-independence-test :as oi]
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

(tu/deftest-kb a-denial-asserted-before-a-separation-is-derived-is-a-conflict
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

(tu/deftest-kb a-denial-asserted-after-a-separation-is-derived-is-a-conflict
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

(tu/deftest-kb a-separation-both-stated-and-derived-stays-in-conflict-until-its-last-support-goes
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

(defn- conflict-sides
  "The sentence sets of the conflicts that name the denial of `(disjoint a b)`."
  [kb a b]
  (let [denial (list 'not (list 'disjoint a b))]
    (into #{}
          (keep (fn [r]
                  (let [ss (into #{} (map :sentence) (:sides r))]
                    (when (contains? ss denial) ss))))
          (v/conflicts kb))))

(defn- reading
  "The answer about `(disjoint a b)` in `below`: `:ask`, the denial's belief or `:absent`,
  and the conflict sentence sets naming the denial."
  [kb a b below]
  (let [denial (list 'not (list 'disjoint a b))
        h (v/handle-of kb denial below)]
    {:ask (v/ask? kb (list 'disjoint a b) below)
     :denial (if h (v/believed? kb h) :absent)
     :conflicts (conflict-sides kb a b)}))

(defn- assert-premise!
  "Assert the premise `op` of the derived-separation clash and return its handle."
  [kb a b c top below op]
  (case op
    :below (v/assert kb (list 'genlCx below top) 'CxUniverse mono)
    :genl (v/assert kb (list 'genl a c) top mono)
    :disjoint (v/assert kb (list 'disjoint c b) top mono)
    :denial (deny! kb a b below)))

(tu/deftest-kb premises-in-every-arrival-order-and-each-retracted-agree
  "The denial, the `genlCx` edge, the `genl` edge and the `disjoint` declaration are
  asserted in every arrival order.  Each premise is retracted in every order and agrees
  with the KB built without it."
  (tu/with-terms [type_a type_b type_c CxTop CxBelow]
    (let [ops [:below :genl :disjoint :denial]
          drop! (fn [hs skip]
                  (doseq [[op h] hs :when (not= op skip)] (v/retract! kb h)))
          build (fn [order]
                  (into {} (map (fn [op]
                                  [op (assert-premise! kb type_a type_b type_c CxTop CxBelow op)]))
                        order))
          read! (fn [] (reading kb type_a type_b CxBelow))
          full (mapv (fn [order]
                       (let [hs (build order) r (read!)]
                         (drop! hs nil)
                         r))
                     (oi/permutations ops))]
      (is (= 1 (count (set full))) "every arrival order gives one reading")
      (is (= {:ask true
              :denial true
              :conflicts #{#{(list 'genl type_a type_c) (list 'disjoint type_b type_c)
                             (list 'not (list 'disjoint type_a type_b))}}}
             (first full)))
      (doseq [p ops
              :let [without (let [hs (build (vec (remove #{p} ops))) r (read!)]
                              (drop! hs nil)
                              r)]]
        (let [rs (mapv (fn [order]
                         (let [hs (build order)]
                           (v/retract! kb (get hs p))
                           (let [r (read!)]
                             (drop! hs p)
                             r)))
                       (oi/permutations ops))]
          (is (= #{without} (set rs)) (str "retracting " p))
          (is (= (if (= p :denial) :absent true) (:denial without))
              (str "the denial's belief without " p))
          (is (= (= p :denial) (:ask without)) (str "ask? without " p))
          (is (empty? (:conflicts without)) (str "conflicts without " p)))))))

(tu/deftest-kb a-stated-and-derived-separation-keeps-its-conflict-until-each-support-order-goes
  "With the separation stated and derived, every retraction order of its three supports
  keeps the conflict until the statement is gone and either the `genl` edge or the
  `disjoint` declaration is gone.  Then no conflict names the denial and it is believed."
  (tu/with-terms [type_a type_b type_c CxTop CxBelow]
    (let [below-h (below! kb CxBelow CxTop)]
      (doseq [order (oi/permutations [:stated :genl :disjoint])]
        (let [s (v/assert kb (list 'disjoint type_a type_b) CxTop mono)
              g (v/assert kb (list 'genl type_a type_c) CxTop mono)
              d (v/assert kb (list 'disjoint type_c type_b) CxTop mono)
              n (deny! kb type_a type_b CxBelow)
              hs {:stated s :genl g :disjoint d}
              remaining (volatile! (set (keys hs)))]
          (is (seq (conflict-sides kb type_a type_b)) "all three supports hold")
          (doseq [p order]
            (v/retract! kb (hs p))
            (vswap! remaining disj p)
            (let [expect (or (contains? @remaining :stated)
                             (and (contains? @remaining :genl) (contains? @remaining :disjoint)))]
              (is (= expect (boolean (seq (conflict-sides kb type_a type_b))))
                  (str "conflict after retracting " p " of " order))
              (is (= expect (v/ask? kb (list 'disjoint type_a type_b) CxBelow))
                  (str "ask? after retracting " p " of " order))
              (when-not expect
                (is (v/believed? kb n))
                (is (empty? (conflict-sides kb type_a type_b))))))
          (v/retract! kb n)))
      (v/retract! kb below-h))))

(tu/deftest-kb a-derived-separation-keeps-its-conflict-while-another-monotonic-path-remains
  "Two monotonic `genl` paths from `type_a` to `type_c` derive the separation.  Retracting
  an edge on one path keeps the conflict through the other, and retracting an edge on the
  other path ends it and leaves the denial believed."
  (tu/with-terms [type_a type_b type_c type_d CxTop CxBelow]
    (let [below-h (below! kb CxBelow CxTop)
          denial-s (list 'not (list 'disjoint type_a type_b))]
      (doseq [[first-edge second-edge] [[:direct :via_d] [:direct :to_c]
                                        [:via_d :direct] [:to_c :direct]]]
        (let [d (v/assert kb (list 'disjoint type_c type_b) CxTop mono)
              g1 (v/assert kb (list 'genl type_a type_c) CxTop mono)
              g2 (v/assert kb (list 'genl type_a type_d) CxTop mono)
              g3 (v/assert kb (list 'genl type_d type_c) CxTop mono)
              n (deny! kb type_a type_b CxBelow)
              disjoint-s (:sentence (v/sentex kb d))
              es {:direct g1 :via_d g2 :to_c g3}]
          (is (seq (conflict-sides kb type_a type_b)))
          (v/retract! kb (es first-edge))
          (let [kept (if (= first-edge :direct) [g2 g3] [g1])
                expected (into #{disjoint-s denial-s}
                               (map #(:sentence (v/sentex kb %))) kept)]
            (is (= #{expected} (conflict-sides kb type_a type_b))
                (str "the remaining path after retracting " first-edge)))
          (v/retract! kb (es second-edge))
          (is (empty? (conflict-sides kb type_a type_b))
              (str "no conflict after retracting " first-edge " then " second-edge))
          (is (not (v/ask? kb (list 'disjoint type_a type_b) CxBelow)))
          (is (v/believed? kb n))
          (doseq [e (remove #{first-edge second-edge} [:direct :via_d :to_c])]
            (v/retract! kb (es e)))
          (v/retract! kb d)
          (v/retract! kb n)))
      (v/retract! kb below-h))))

(tu/deftest-kb a-derived-separation-over-a-default-declaration-forms-no-clash
  "A `:default` `disjoint` declaration, a `:monotonic` `genl` edge and a `:monotonic`
  denial: the derived separation is answered in the lower context, the denial is
  believed, and the pair forms no conflict.  The clash check reads a monotonic literal."
  (tu/with-terms [type_a type_b type_c CxTop CxBelow]
    (below! kb CxBelow CxTop)
    (v/assert kb (list 'disjoint type_c type_b) CxTop)
    (v/assert kb (list 'genl type_a type_c) CxTop mono)
    (let [n (deny! kb type_a type_b CxBelow)]
      (is (v/ask? kb (list 'disjoint type_a type_b) CxBelow))
      (is (v/believed? kb n))
      (is (empty? (conflict-sides kb type_a type_b))))))

(tu/deftest-kb a-default-genl-edge-carries-no-derived-separation-clash
  "A `:default` `genl` edge derives the separation `ask?` answers in the lower context.
  The monotonic denial forms no conflict over that climb, as the membership clash reports
  read only `:monotonic` climbs."
  (tu/with-terms [type_a type_b type_c CxTop CxBelow]
    (below! kb CxBelow CxTop)
    (v/assert kb (list 'disjoint type_c type_b) CxTop mono)
    (v/assert kb (list 'genl type_a type_c) CxTop)
    (let [n (deny! kb type_a type_b CxBelow)]
      (is (v/ask? kb (list 'disjoint type_a type_b) CxBelow))
      (is (v/believed? kb n))
      (is (empty? (conflict-sides kb type_a type_b))))))

(defn- disjoint-side-contexts
  "The contexts of the `disjoint` sides of every conflict naming the denial of `(disjoint a b)`."
  [kb a b]
  (let [denial (list 'not (list 'disjoint a b))]
    (into #{}
          (comp (filter #(some (fn [s] (= denial (:sentence s))) (:sides %)))
                (mapcat :sides)
                (filter #(= 'disjoint (first (:sentence %))))
                (map :context))
          (v/conflicts kb))))

(tu/deftest-kb a-support-the-denial-cannot-see-does-not-hide-the-clash
  "A monotonic `(disjoint c b)` in a context the denial cannot see does not stop the
  conflict through a `(disjoint c b)` the denial sees, in either arrival order."
  (doseq [visible-first? [true false]]
    (tu/with-terms [type_a type_b type_c CxTop1 CxTop2 CxBelow]
      (below! kb CxBelow CxTop1)
      (v/assert kb (list 'genl type_a type_c) CxTop1 mono)
      (let [d (deny! kb type_a type_b CxBelow)]
        (doseq [cx (if visible-first? [CxTop1 CxTop2] [CxTop2 CxTop1])]
          (v/assert kb (list 'disjoint type_c type_b) cx mono))
        (is (contains? (conflicted kb) d) (str "visible-first " visible-first?))
        (is (= #{CxTop1} (disjoint-side-contexts kb type_a type_b))
            "the conflict names the supporter the denial sees")))))

(tu/deftest-kb both-visible-supports-are-named-in-every-arrival-order
  "Two monotonic `(disjoint c b)` declarations in contexts the denial sees are both named
  by the conflicts, whichever arrives first."
  (doseq [top1-first? [true false]]
    (tu/with-terms [type_a type_b type_c CxTop1 CxTop2 CxBelow]
      (below! kb CxBelow CxTop1)
      (below! kb CxBelow CxTop2)
      (v/assert kb (list 'genl type_a type_c) CxTop1 mono)
      (let [d (deny! kb type_a type_b CxBelow)]
        (doseq [cx (if top1-first? [CxTop1 CxTop2] [CxTop2 CxTop1])]
          (v/assert kb (list 'disjoint type_c type_b) cx mono))
        (is (contains? (conflicted kb) d) (str "top1-first " top1-first?))
        (is (= #{CxTop1 CxTop2} (disjoint-side-contexts kb type_a type_b))
            "both supporters are named")))))

(tu/deftest-kb a-genl-supporter-the-denial-cannot-see-does-not-hide-the-clash
  "A monotonic `(genl a c)` in a context the denial cannot see does not hide the conflict
  through a `(genl a c)` the denial sees, whichever context name sorts first."
  (doseq [[unrelated visible] (let [cx-a (tu/tmp-ctx) cx-z (tu/tmp-ctx)]
                                [[cx-z cx-a] [cx-a cx-z]])]
    (tu/with-terms [type_a type_b type_c CxBelow]
      (v/assert kb (list 'genlCx CxBelow visible) 'CxUniverse mono)
      (v/assert kb (list 'disjoint type_c type_b) visible mono)
      (let [d (deny! kb type_a type_b CxBelow)]
        (v/assert kb (list 'genl type_a type_c) unrelated mono)
        (v/assert kb (list 'genl type_a type_c) visible mono)
        (is (contains? (conflicted kb) d)
            (str "unrelated " unrelated " visible " visible))))))

(tu/deftest-kb restrengthening-a-premise-to-monotonic-forms-the-derived-clash
  "A `:default` `disjoint` declaration, `genl` edge or denial restated at `:monotonic`
  forms the derived clash, as asserting it `:monotonic` first does."
  (doseq [which [:disjoint :genl :denial]]
    (tu/with-terms [type_a type_b type_c CxTop CxBelow]
      (below! kb CxBelow CxTop)
      (let [d (v/assert kb (list 'not (list 'disjoint type_a type_b)) CxBelow
                        (if (= which :denial) {} mono))]
        (v/assert kb (list 'genl type_a type_c) CxTop (if (= which :genl) {} mono))
        (v/assert kb (list 'disjoint type_c type_b) CxTop (if (= which :disjoint) {} mono))
        (is (empty? (conflict-sides kb type_a type_b)) (str "default " which))
        (case which
          :disjoint (v/assert kb (list 'disjoint type_c type_b) CxTop mono)
          :genl (v/assert kb (list 'genl type_a type_c) CxTop mono)
          :denial (v/assert kb (list 'not (list 'disjoint type_a type_b)) CxBelow mono))
        (is (contains? (conflicted kb) d) (str "restrengthened " which))
        (is (v/ask? kb (list 'disjoint type_a type_b) CxBelow))
        (is (v/believed? kb d))))))

(tu/deftest-kb a-genlCx-edge-exposes-a-support-and-forms-the-conflict
  "A denial in CxBelow sees neither the `disjoint` declaration nor the `genl` edge until
  a `genlCx` edge exposes their context.  The edge forms the conflict and its retraction
  removes it, with the denial believed."
  (tu/with-terms [type_a type_b type_c CxTop CxBelow]
    (v/assert kb (list 'genl type_a type_c) CxTop mono)
    (v/assert kb (list 'disjoint type_c type_b) CxTop mono)
    (let [d (deny! kb type_a type_b CxBelow)]
      (is (empty? (conflict-sides kb type_a type_b)))
      (let [edge (below! kb CxBelow CxTop)]
        (is (contains? (conflicted kb) d))
        (is (= #{#{(list 'genl type_a type_c) (list 'disjoint type_b type_c)
                   (list 'not (list 'disjoint type_a type_b))}}
               (conflict-sides kb type_a type_b)))
        (v/retract! kb edge)
        (is (empty? (conflict-sides kb type_a type_b)))
        (is (v/believed? kb d))))))

(tu/deftest-kb a-missing-denial-type-index-is-rebuilt-on-a-new-denial
  "An image's candidate index with `::ddenials` and no `::dden-types` keeps the old pair
  after a new unrelated denial arrives and the separation edges are asserted."
  (tu/with-terms [type_a type_b type_c type_x type_y CxTop CxBot]
    (below! kb CxBot CxTop)
    (let [old (deny! kb type_a type_b CxBot)]
      (swap! (reasoning/nogood-candidates kb) dissoc ::neg/dden-types)
      (deny! kb type_x type_y CxBot)
      (v/assert kb (list 'genl type_a type_c) CxTop mono)
      (v/assert kb (list 'disjoint type_c type_b) CxTop mono)
      (is (contains? (conflicted kb) old))
      (is (v/ask? kb (list 'disjoint type_a type_b) CxBot)))))

(tu/deftest-kb a-missing-denial-type-index-survives-a-retraction
  "An image's candidate index with `::ddenials` and no `::dden-types` keeps the other
  pair after one pair's denial retracts and the separation edges are asserted."
  (tu/with-terms [type_a type_b type_c type_x type_y CxTop CxBot]
    (below! kb CxBot CxTop)
    (let [keep (deny! kb type_a type_b CxBot)
          gone (deny! kb type_x type_y CxBot)]
      (swap! (reasoning/nogood-candidates kb) dissoc ::neg/dden-types)
      (v/retract! kb gone)
      (v/assert kb (list 'genl type_a type_c) CxTop mono)
      (v/assert kb (list 'disjoint type_c type_b) CxTop mono)
      (is (contains? (conflicted kb) keep))
      (is (v/ask? kb (list 'disjoint type_a type_b) CxBot)))))

(tu/deftest-kb a-recovered-store-rediscovers-the-derived-separation-clash
  "A `recover` rebuilds the denial type index and rediscovers the conflict."
  (tu/with-terms [type_a type_b type_c CxTop CxBelow]
    (below! kb CxBelow CxTop)
    (v/assert kb (list 'genl type_a type_c) CxTop mono)
    (v/assert kb (list 'disjoint type_c type_b) CxTop mono)
    (let [d (deny! kb type_a type_b CxBelow)]
      (is (contains? (conflicted kb) d))
      (v/recover kb)
      (is (contains? (conflicted kb) d))
      (is (v/ask? kb (list 'disjoint type_a type_b) CxBelow)))))
