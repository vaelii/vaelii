;; SPDX-License-Identifier: SSPL-1.0
;; Copyright © 2026 Vaelii LLC and the Vaelii contributors.
(ns vaelii.time-extents-kb-test
  "The index of literal times answers which slices contain which as the engine does over
  the edges it stores, on slices written in one pass with no other edge between them."
  (:require [clojure.test :refer [is use-fixtures]]
            [vaelii.core :as v]
            [vaelii.impl.taxonomy :as tax]
            [vaelii.impl.time-extents :as te]
            [vaelii.impl.types.reasoning :as reasoning]
            [vaelii.test-util :as tu]))

(use-fixtures :once (tu/loaded tu/load-core!))
(use-fixtures :each (tu/neutral))

(defn- iso [y m d h] (format "%04d-%02d-%02dT%02d:00:00" y m d h))

(defn- random-time [^java.util.Random r]
  (let [n #(+ (long %1) (.nextInt r (int (- (long %2) (long %1)))))
        y (n 1999 2002) m (n 1 5) d (n 1 5) h (n 0 4)
        i (list 'InstantFn y m d h 0 0)]
    (case (int (n 0 9))
      0 (list 'YearFn y)
      1 (list 'MonthFn y m)
      2 (list 'DayFn y m d)
      3 i
      4 (list 'IntervalAfterFn i)
      5 (list 'IntervalBeforeFn i)
      6 (list 'DatetimeFn (format "%04d-%02d-%02dT%02d:00Z" y m d h))
      7 (list 'DatetimeFn (iso y m d h))
      (list 'DatetimeRangeFn (iso y m d h) (iso (+ y (n 1 3)) (n 1 5) (n 1 5) h)))))

(tu/deftest-kb the-index-and-the-stored-edges-agree-on-who-sees-whom
  (doseq [s '[(unreifiable_function YearFn) (unreifiable_function MonthFn) (unreifiable_function DayFn)
              (unreifiable_function DatetimeFn) (unreifiable_function DatetimeRangeFn)]]
    (v/assert kb s 'CxUniverse))
  (doseq [seed (range 6)]
    (tu/with-terms [Rain]
      (let [cxfn  (symbol (str (gensym "CxTmpExtent") "Fn"))
            _     (doseq [s [(list 'result cxfn 'context)
                             (list 'contextArgSubrelation cxfn 2 'subintervalOf)
                             (list 'contextArgSubrelation cxfn 2 'subtimeOf)]]
                    (v/assert kb s 'CxUniverse))
            r     (java.util.Random. seed)
            times (distinct (repeatedly 24 #(random-time r)))
            slice (into {} (map (fn [t] [t (:context (v/sentex kb (v/assert kb (list 'weather Rain)
                                                                            (list cxfn 'CxMonad t))))]))
                        times)
            index (reduce #(te/add %1 %2 %2) nil times)
            wrong (for [a times
                        :let [in (set (te/containing index a))]
                        b times
                        :when (and (not= a b)
                                   (not= (contains? in b) (v/sees? kb (slice a) (slice b))))]
                    {:inner a :outer b :index (contains? in b)})]
        (is (< 40 (count (for [a times, b (te/containing index a) :when (not= a b)] b)))
            "the slices nest often enough for the comparison to mean something")
        (is (empty? wrong) (str "seed " seed ": " (count wrong) " differ, " (pr-str (take 12 wrong))))))))

(defn- agree?
  "Does the KB's own index answer each of `slices`, `{expression context}`, as `sees?`
  does over the stored edges, both ways?"
  [kb slices]
  (let [tax (reasoning/taxonomy kb)]
    (every? (fn [[e k]]
              (let [other (fn [f] (set (for [[e2 k2] slices :when (and (not= e e2) (f k2))] k2)))]
                (and (= (other #(v/sees? kb k %)) (disj (set (tax/contexts-around tax e 2)) k))
                     (= (other #(v/sees? kb % k)) (disj (set (tax/contexts-within tax e 2)) k)))))
            slices)))

(tu/deftest-kb the-kb-keeps-the-index-in-step-with-its-slices
  (doseq [s '[(unreifiable_function YearFn) (unreifiable_function MonthFn) (unreifiable_function DayFn)
              (unreifiable_function DatetimeFn) (unreifiable_function DatetimeRangeFn)]]
    (v/assert kb s 'CxUniverse))
  (tu/with-terms [Rain CxTmpOther]
    (let [cxfn  (symbol (str (gensym "CxTmpExtent") "Fn"))
          _     (doseq [s [(list 'result cxfn 'context)
                           (list 'contextArgSubrelation cxfn 2 'subintervalOf)
                           (list 'contextArgSubrelation cxfn 2 'subtimeOf)]]
                  (v/assert kb s 'CxUniverse))
          r     (java.util.Random. 11)
          tax   (reasoning/taxonomy kb)
          put!  (fn [e] (v/assert kb (list 'weather Rain) e))
          exprs (mapv #(list cxfn 'CxMonad %) (distinct (repeatedly 20 #(random-time r))))
          hs    (into {} (map (juxt identity put!)) exprs)
          slice (into {} (map (fn [[e h]] [e (:context (v/sentex kb h))])) hs)
          apart (put! (list cxfn CxTmpOther (nth (first exprs) 2)))
          held  #(count (filter (fn [[k _]] (= cxfn (first k))) (:extents @tax)))]
      (is (agree? kb slice))
      (is (= 2 (held)) "a slice of another context has an index of its own")
      (let [[gone left] (split-at 8 exprs)]
        (doseq [e gone] (v/retract! kb (hs e)))
        (is (agree? kb (select-keys slice left)) "after slices are collected")
        (doseq [e gone] (put! e))
        (is (agree? kb slice) "after they are written again under the same names"))
      (doseq [h (cons apart (keep #(v/handle-of kb (list 'weather Rain) (slice %)) exprs))] (v/retract! kb h))
      (is (zero? (held)) "nothing is held once every slice is collected"))))

(defn- misordered
  "The pairs of `ks` on which `slices-around` or `slices-within` differs from `sees?` over
  the stored edges, and how many pairs `sees?` orders.  `ks` maps each context to its time;
  a moment and an open-ended time keep their stored edge, so that pair is left out."
  [kb ks]
  (let [tax (reasoning/taxonomy kb)
        up  (into {} (map (juxt identity #(tax/slices-around tax %))) (keys ks))
        dn  (into {} (map (juxt identity #(tax/slices-within tax %))) (keys ks))
        all (for [[a ta] ks, [b tb] ks
                  :when (not (or (= a b) (and (= 'InstantFn (first ta))
                                              ('#{IntervalAfterFn IntervalBeforeFn} (first tb)))))]
              [a b (v/sees? kb a b)])]
    {:ordered (count (filter peek all))
     :wrong   (vec (for [[a b sees?] all
                         :when (or (not= sees? (contains? (up a) b)) (not= sees? (contains? (dn b) a)))]
                     [a b sees?]))}))

(tu/deftest-kb the-declared-order-and-the-stored-edges-agree
  (doseq [s '[(unreifiable_function YearFn) (unreifiable_function MonthFn) (unreifiable_function DayFn)
              (unreifiable_function DatetimeFn) (unreifiable_function DatetimeRangeFn)]]
    (v/assert kb s 'CxUniverse))
  (doseq [[seed orders] (map-indexed vector '[[subintervalOf] [subtimeOf] [subintervalOf subtimeOf]])]
    (tu/with-terms [Rain CxTmpOther]
      (let [cxfn     (symbol (str (gensym "CxTmpExtent") "Fn"))
            _        (v/assert kb (list 'result cxfn 'context) 'CxUniverse)
            declare! #(v/assert kb (list 'contextArgSubrelation cxfn 2 %) 'CxUniverse)
            hs       (mapv declare! orders)
            r        (java.util.Random. (+ 40 seed))
            slice    #(:context (v/sentex kb (v/assert kb (list 'weather Rain) %)))
            times    (distinct (into '[(YearFn 2000) (InstantFn 2000 2 3 1 0 0)]
                                     (repeatedly 34 #(random-time r))))
            ks       (into {} (concat (map #(vector (slice (list cxfn 'CxMonad %)) %) times)
                                      (map #(vector (slice (list cxfn CxTmpOther %)) %) (take 6 times))))
            check    (fn [why some?]
                       (let [{:keys [ordered wrong]} (misordered kb ks)]
                         (is (= some? (pos? ordered)) (str orders ", " why ": " ordered " pairs ordered"))
                         (is (empty? wrong) (str orders ", " why ": " (count wrong) " differ, " (pr-str (take 4 wrong))))))]
        (check "declared" true)
        (v/retract! kb (first hs))
        (check "the first declaration withdrawn" (boolean (next orders)))
        (declare! (first orders))
        (check "declared again" true)))))
