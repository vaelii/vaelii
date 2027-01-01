;; SPDX-License-Identifier: SSPL-1.0
;; Copyright © 2026 Vaelii LLC and the Vaelii contributors.
(ns vaelii.time-extents-test
  "The index of literal times agrees with the calendar's own comparators on every pair, and
  finds an answer without visiting what is not in it."
  (:require [clojure.test :refer [deftest is testing]]
            [vaelii.impl.datetime :as dt]
            [vaelii.impl.time-extents :as te]))

(defn- instant [y m d h] (list 'InstantFn y m d h 0 0))
(defn- shuffled [coll ^java.util.Random r]
  (let [l (java.util.ArrayList. ^java.util.Collection (vec coll))] (java.util.Collections/shuffle l r) (vec l)))
(defn- iso [y m d h] (format "%04d-%02d-%02dT%02d:00:00" y m d h))

(defn- random-time [^java.util.Random r]
  (let [n #(+ (long %1) (.nextInt r (int (- (long %2) (long %1)))))
        y (n 1999 2002) m (n 1 5) d (n 1 5) h (n 0 4)]
    (case (int (n 0 9))
      0 (list 'YearFn y)
      1 (list 'MonthFn y m)
      2 (list 'DayFn y m d)
      3 (instant y m d h)
      4 (list 'IntervalAfterFn (instant y m d h))
      5 (list 'IntervalBeforeFn (instant y m d h))
      6 (list 'DatetimeFn (format "%04d-%02d-%02dT%02d:00Z" y m d h))
      7 (list 'DatetimeFn (iso y m d h))
      (list 'DatetimeRangeFn (iso y m d h) (iso (+ y (n 0 2)) (n m 6) (n d 6) (n h 5))))))

(defn- open [t] (when (#{'IntervalAfterFn 'IntervalBeforeFn} (first t)) t))

(defn- in?
  "Does literal time `a` lie in `b`, by the calendar's comparators, with an open time read
  from its one moment?"
  [a b]
  (let [w #(dt/instant-fields (second %))
        lo (fn [t] (cond (= 'IntervalAfterFn (first t)) (w t) (open t) nil
                         :else (or (dt/instant-fields t) (first (dt/extent t)))))
        hi (fn [t] (cond (= 'IntervalBeforeFn (first t)) (w t) (open t) nil
                         :else (or (dt/instant-fields t) (second (dt/extent t)))))]
    (cond
      (dt/utc-extent a) (dt/subinterval? a b)
      (dt/utc-extent b) false
      (= 'IntervalAfterFn (first b))  (boolean (when-let [s (lo a)] (<= (compare (w b) s) 0)))
      (= 'IntervalBeforeFn (first b)) (boolean (when-let [e (hi a)]
                                                 ((if (dt/instant-fields a) neg? #(<= (long %) 0))
                                                  (compare e (w b)))))
      (open a) false
      :else (or (dt/subinterval? a b) (dt/instant-within? a b)))))

(defn- index-differences
  "Each time the index and the comparators place differently in the world of `seed`, and how
  many questions both were asked: `[differences asked]`."
  [seed]
  (let [r     (java.util.Random. seed)
        times (into {} (map (fn [k] [k (random-time r)])) (range 60))
        index (reduce-kv te/add nil times)
        gone  (set (take 20 (shuffled (keys times) r)))
        left  (reduce #(te/remove-at %1 %2 (times %2)) index gone)
        asked (for [[held index] [[times index] [(apply dissoc times gone) left]]
                    [_ t] times
                    :let [want (fn [f] (into #{} (comp (filter #(f (val %))) (map key)) held))]
                    [side want got] [[:around (want #(in? t %)) (te/containing index t)]
                                     [:within (want #(in? % t)) (te/contained index t)]]]
                [(= want (set got)) seed side t])]
    [(remove first asked) (count asked)]))

(deftest the-index-agrees-with-the-comparators-on-every-pair
  (let [worlds (map index-differences (range 40))]
    (is (= [] (take 3 (mapcat first worlds))))
    (is (= 9600 (reduce + (map second worlds))) "60 times, asked both ways of two indexes in 40 worlds")))

(deftest the-nearest-times-are-the-ones-no-other-stands-between
  ;; against the definition: of the times around one, those with no other of them inside
  (let [strict? (fn [a b] (and (te/in? a b) (not (te/in? b a))))
        rows    (for [seed (range 40)
                      :let [r     (java.util.Random. seed)
                            times (into {} (map (fn [k] [k (random-time r)])) (range 60))
                            index (reduce-kv te/add nil times)]
                      [_ t] times
                      :let [closed? (dt/instant-term? t)
                            around  (into {} (filter (fn [[_ u]] (and (strict? t u) (not (and closed? (open u)))))) times)
                            within  (into {} (filter (fn [[_ u]] (strict? u t))) times)
                            least   (fn [m f] (into #{} (comp (remove (fn [[_ u]] (some #(f % u) (vals m)))) (map key)) m))]
                      [side want got] [[:around (least around strict?) (te/nearest-around index t closed?)]
                                       [:within (least within #(strict? %2 %1)) (te/nearest-within index t)]
                                       [:same (into #{} (comp (filter #(= (te/bounds t) (te/bounds (val %)))) (map key)) times)
                                        (te/same index t)]]]
                  [(= want (set got)) seed side t want got])]
    (is (= [] (take 3 (remove first rows))))
    (is (= 7200 (count rows)))))

(defn- tree-height
  "The height of tree `t`; fails when two branches of a node differ by more than one."
  [t]
  (if (nil? t)
    0
    (let [l (long (tree-height (:left t))) r (long (tree-height (:right t)))]
      (when (< 1 (abs (- l r))) (is false (str "branches of height " l " and " r)))
      (inc (max l r)))))

(deftest no-arrival-order-makes-a-tall-tree
  (let [n     3000
        times (mapv (fn [k] [k (list 'IntervalAfterFn (instant (+ 1000 (quot (long k) 28)) 1 (inc (rem (long k) 28)) 0))])
                    (range n))
        build #(reduce (fn [i [k t]] (te/add i k t)) nil %)
        limit (* 1.45 (/ (Math/log (+ n 2)) (Math/log 2)))]
    (doseq [[order ts] {"earliest first" times "latest first" (rseq times)
                        "shuffled" (shuffled times (java.util.Random. 3))}]
      (let [index (build ts)]
        (is (<= (tree-height (:local index)) limit) order)
        (is (= #{(dec n)} (set (te/contained index (second (peek times))))) order)
        (let [half (reduce (fn [i [k t]] (te/remove-at i k t)) index (take (quot n 2) ts))]
          (is (<= (tree-height (:local half)) limit) (str order ", half removed"))
          (is (nil? (not-empty (reduce (fn [i [k t]] (te/remove-at i k t)) half (drop (quot n 2) ts))))))))))

(deftest a-removed-longest-time-leaves-the-next-one-findable
  (let [span  (fn [from to] (list 'DatetimeRangeFn (iso 2000 1 from 0) (iso 2000 1 to 0)))
        times (into {:longest (span 1 28) :next (span 2 27)} (for [k (range 3 14)] [k (span k (+ (long k) 2))]))
        probe (instant 2000 1 26 0)]
    (doseq [seed (range 20)]
      (let [index (reduce (fn [i [k t]] (te/add i k t)) nil (shuffled times (java.util.Random. seed)))]
        (is (= #{:longest :next} (set (te/containing index probe))))
        (is (= [:next] (te/containing (te/remove-at index :longest (times :longest)) probe)))))))

(deftest a-named-time-is-not-held
  (is (nil? (te/bounds 'Spring)))
  (is (nil? (te/bounds '(IntervalAfterFn Mar1))))
  (is (nil? (te/bounds '(YearFn 9999))) "the calendar names no end for it")
  (is (nil? (te/add nil :k 'Spring)))
  (is (nil? (te/containing (te/add nil :k '(YearFn 2000)) 'Spring))))

(defn- visits [f] (binding [te/*visits* (volatile! 0)] [(count (f)) @te/*visits*]))

(defn- day [i] (let [i (long i)] [(+ 2000 (quot i 336)) (inc (rem (quot i 28) 12)) (inc (rem i 28))]))

(deftest an-answer-costs-its-size-and-not-the-index
  (doseq [n [500 4000]]
    (let [at     (fn [i h] (let [[y m d] (day i)] (iso y m d h)))
          past   (reduce (fn [i k] (te/add i k (list 'DatetimeRangeFn (at k 1) (at k 2)))) nil (range n))
          [y m d] (day (+ (long n) 5))
          log    (* 6 (/ (Math/log n) (Math/log 2)))]
      (testing (str n " disjoint ranges in the past")
        (let [[found seen] (visits #(te/containing past (instant y m d 0)))]
          (is (zero? found))
          (is (< seen log) (str "visited " seen)))
        (let [[found seen] (visits #(te/contained past (list 'DatetimeRangeFn (at 10 0) (at 14 3))))]
          (is (= 5 found))
          (is (< seen (* 2 log)) (str "visited " seen))))
      (testing (str n " open-ended times, every end tied")
        (let [open' (reduce (fn [i k] (let [[y m d] (day k)] (te/add i k (list 'IntervalAfterFn (instant y m d 0))))) nil (range n))
              [found seen] (visits #(te/containing open' (let [[y m d] (day 9)] (instant y m d 1))))]
          (is (= 10 found))
          (is (< seen (* 2 log)) (str "visited " seen)))))))
