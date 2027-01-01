;; SPDX-License-Identifier: SSPL-1.0
;; Copyright © 2026 Vaelii LLC and the Vaelii contributors.
(ns vaelii.containment-support-test
  "What a conclusion drawn across two nested time slices rests on: the two intervals'
  containment, and no slice between them (docs/context-nat.md).

  A fact in the outer slice and a fact in the inner one meet in the inner one, where a
  forward rule fires.  No test asks a containment question before the write that fires the
  rule, so a containment read cannot do the write's work for it."
  (:require [clojure.test :refer [deftest is testing use-fixtures]]
            [vaelii.core :as v]
            [vaelii.impl.jtms :as jtms]
            [vaelii.impl.taxonomy :as tax]
            [vaelii.impl.types.reasoning :as reasoning]
            [vaelii.test-util :as tu]))

(use-fixtures :once (tu/loaded tu/load-core!))
(use-fixtures :each (tu/neutral))

(def ^:private U 'CxUniverse)

(defn- declare-slices!
  "Declare a fresh context function ordered by `subintervalOf` and `subtimeOf` on its
  second argument, and the rule that joins a `weather` fact with a `holiday` fact.
  Returns a function from a time to the slice of `CxMonad` at it."
  [kb gloomy]
  (let [cxfn (symbol (str (gensym "CxTmpNested") "Fn"))]
    (doseq [s ['(unreifiable_function YearFn)
               '(unreifiable_function MonthFn)
               (list 'result cxfn 'context)
               (list 'contextArgSubrelation cxfn 2 'subintervalOf)
               (list 'contextArgSubrelation cxfn 2 'subtimeOf)]]
      (v/assert kb s U))
    (v/assert kb (list 'implies '(and (weather ?w) (holiday ?h)) (list gloomy '?h '?w)) U
              {:direction :forward})
    #(list cxfn 'CxMonad %)))

(defn- instant [y m d] (list 'InstantFn y m d 0 0 0))

(tu/deftest-kb a-conclusion-across-nested-slices-outlives-the-slice-between-them
  (doseq [outer-last? [false true]]
    (tu/with-terms [gloomyOn Rain Feast Between]
      (let [at      (declare-slices! kb gloomyOn)
            outer   (at '(YearFn 2000))
            inner   (at (instant 2000 3 15))
            rain!   #(v/assert kb (list 'weather Rain) outer)
            feast!  #(v/assert kb (list 'holiday Feast) inner)
            _       (when-not outer-last? (rain!))
            h-feast (feast!)
            h-mid   (v/assert kb (list 'weather Between) (at '(MonthFn 2000 3)))
            _       (when outer-last? (rain!))
            k       (:context (v/sentex kb h-feast))
            handle  #(v/handle-of kb (list gloomyOn Feast Rain) k)
            h       (handle)]
        (testing (str "outer fact last: " outer-last?)
          (is (some? h) "the outer fact and the inner one fire the rule in the inner slice")
          (is (v/believed? kb h))
          (v/retract! kb h-mid)
          (is (= h (handle)) "the conclusion keeps its handle when the middle slice goes")
          (is (v/believed? kb h)))))))

(tu/deftest-kb a-conclusion-across-slices-goes-and-returns-with-the-containment
  (tu/with-terms [gloomyOn Rain Feast Spring]
    (let [at     (declare-slices! kb gloomyOn)
          end!   #(v/assert kb (list 'endOf Spring %) U)
          _      (doseq [s [(list 'time_interval Spring) (list 'startOf Spring (instant 2000 3 1))]]
                   (v/assert kb s U))
          h-end  (end! (instant 2000 6 1))
          _      (v/assert kb (list 'weather Rain) (at Spring))
          k      (:context (v/sentex kb (v/assert kb (list 'holiday Feast) (at '(MonthFn 2000 5)))))
          drawn? #(boolean (some->> (v/handle-of kb (list gloomyOn Feast Rain) k) (v/believed? kb)))]
      (is (drawn?) "May lies in the interval")
      (v/retract! kb h-end)
      (let [h-short (end! (instant 2000 5 15))]
        (is (not (drawn?)) "May and the interval overlap, and neither contains the other")
        (v/retract! kb h-short)
        (is (not (drawn?)) "an interval with no stated end contains no month")
        (end! (instant 2000 6 1))
        (is (drawn?) "the end restored, with no new fact in either slice")))))

(tu/deftest-kb a-first-bound-alone-fires-the-rule-across-the-containment-it-makes
  ;; No end is stated until both facts and the rule are in, so no earlier proof exists to
  ;; revive: the bound's own arrival has to find the inner slice.
  (doseq [last-bound ['endOf 'startOf]]
    (tu/with-terms [gloomyOn Rain Feast Spring]
      (let [at     (declare-slices! kb gloomyOn)
            bounds {'startOf (instant 2000 3 1) 'endOf (instant 2000 6 1)}
            state! #(v/assert kb (list % Spring (bounds %)) U)
            _      (v/assert kb (list 'time_interval Spring) U)
            _      (state! (if (= 'endOf last-bound) 'startOf 'endOf))
            _      (v/assert kb (list 'weather Rain) (at Spring))
            k      (:context (v/sentex kb (v/assert kb (list 'holiday Feast) (at '(MonthFn 2000 5)))))
            drawn  #(v/handle-of kb (list gloomyOn Feast Rain) k)]
        (testing (str "stated last: " last-bound)
          (is (nil? (drawn)) "one bound contains no month")
          (state! last-bound)
          (is (some? (drawn)) "the second bound fires the rule, with no new fact in either slice"))))))

(tu/deftest-kb a-containment-arriving-behind-a-stated-path-holds-the-conclusion-alone
  ;; The stated path carries the conclusion first, so the bound's arrival changes no answer.
  ;; What it adds shows only once the stated path goes.  Stated directly, the edge has two
  ;; reasons; through an ordinary context between them, the slices have two paths.
  (doseq [bridged? [false true]]
    (tu/with-terms [gloomyOn Rain Feast Spring CxTmpBridge]
      (let [at     (declare-slices! kb gloomyOn)
            _      (doseq [s [(list 'time_interval Spring) (list 'startOf Spring (instant 2000 3 1))]]
                     (v/assert kb s U))
            outer  (:context (v/sentex kb (v/assert kb (list 'weather Rain) (at Spring))))
            inner  (:context (v/sentex kb (v/assert kb (list 'holiday Feast) (at '(MonthFn 2000 5)))))
            handle #(v/handle-of kb (list gloomyOn Feast Rain) inner)
            drawn? #(boolean (some->> (handle) (v/believed? kb)))]
        (testing (str "through a context between them: " bridged?)
          (is (not (drawn?)) "neither a stated path nor a containment yet")
          (let [h-edge (v/assert kb (list 'genlCx inner (if bridged? CxTmpBridge outer)) U)
                _      (when bridged? (v/assert kb (list 'genlCx CxTmpBridge outer) U))
                _      (is (drawn?) "the stated path carries the conclusion")
                h      (handle)
                h-end  (v/assert kb (list 'endOf Spring (instant 2000 6 1)) U)]
            (is (= h (handle)) "the containment arrives and changes no answer")
            (v/retract! kb h-edge)
            (is (drawn?) "the containment holds the conclusion with the stated path gone")
            (v/retract! kb h-end)
            (is (not (drawn?)) "and the conclusion goes with the containment")
            (when bridged?
              (is (= [true false] [(v/sees? kb CxTmpBridge outer) (v/sees? kb inner outer)])
                  "the stated half of the path is untouched"))))))))

(tu/deftest-kb containment-joins-stored-edges-on-both-sides-of-it
  ;; `Reader -> inner` and `outer -> Parent` are stated, and only containment joins inner to
  ;; outer, so the containment step is in the middle of the path from Reader to Parent.
  (doseq [down-first? [true false]]
    (tu/with-terms [gloomyOn Rain Feast Spring CxTmpReader CxTmpParent]
      (let [at    (declare-slices! kb gloomyOn)
            end!  #(v/assert kb (list 'endOf Spring %) U)
            tax   (reasoning/taxonomy kb)
            down  #(contains? (set (tax/context-down tax CxTmpParent)) CxTmpReader)
            up    #(contains? (set (tax/context-up tax CxTmpReader)) CxTmpParent)
            sees  #(v/sees? kb CxTmpReader CxTmpParent)
            reads #(if down-first?
                     (let [d (down)] [d (sees) (up)])
                     (let [s (sees) u (up)] [(down) s u]))
            _     (doseq [s [(list 'time_interval Spring) (list 'startOf Spring (instant 2000 3 1))]]
                    (v/assert kb s U))
            h-end (end! (instant 2000 6 1))
            outer (:context (v/sentex kb (v/assert kb (list 'weather Rain) (at Spring))))
            inner (:context (v/sentex kb (v/assert kb (list 'holiday Feast) (at '(MonthFn 2000 5)))))]
        (v/assert kb (list 'genlCx CxTmpReader inner) U)
        (v/assert kb (list 'genlCx outer CxTmpParent) U)
        (testing (str "who sees Parent asked first: " down-first?)
          (is (= [true true true] (reads)) "[down sees up] through the containment")
          (v/retract! kb h-end)
          (let [h-short (end! (instant 2000 5 15))]
            (is (= [false false false] (reads)) "the slices overlap, and neither contains the other")
            (v/retract! kb h-short)
            (end! (instant 2000 6 1))
            (is (= [true true true] (reads)) "the end restored, with both stated edges untouched")))))))

(tu/deftest-kb facts-in-two-overlapping-slices-meet-in-the-slice-inside-both
  ;; Neither outer slice sees the other, and no edge is stated: the common slice below both
  ;; is found through containment alone, and the rule fires there.
  (doseq [inner-last? [false true]]
    (tu/with-terms [gloomyOn Rain Feast Fog]
      (let [at     (declare-slices! kb gloomyOn)
            put!   (fn [s t] (:context (v/sentex kb (v/assert kb s (at t)))))
            inner! #(put! (list 'weather Fog) '(MonthFn 2000 5))
            inner  (when-not inner-last? (inner!))
            a      (put! (list 'weather Rain) '(DatetimeRangeFn "2000-01-01T00:00:00" "2000-06-30T23:59:59"))
            b      (put! (list 'holiday Feast) '(DatetimeRangeFn "2000-04-01T00:00:00" "2000-09-30T23:59:59"))
            inner  (or inner (inner!))
            drawn  #(some->> (v/handle-of kb (list gloomyOn Feast Rain) %) (v/believed? kb))]
        (testing (str "inner slice last: " inner-last?)
          (is (true? (drawn inner)) "the rule fires in the slice inside both")
          (is (= [nil nil] [(drawn a) (drawn b)]) "and in neither outer slice")
          (is (= #{inner} (set (tax/maximal-common-descendant-contexts (reasoning/taxonomy kb) [a b]))))
          (is (= [false false] [(v/sees? kb a b) (v/sees? kb b a)])))))))

(tu/deftest-kb a-conclusion-moves-up-to-a-new-slice-and-back-when-it-goes
  ;; The two facts meet first in two small slices.  A slice around both, still inside both
  ;; outer ones, is a more general place for the one conclusion, and holds it alone.
  (tu/with-terms [gloomyOn Rain Feast Fog Mist Wide]
    (let [at     (declare-slices! kb gloomyOn)
          put!   (fn [s t] (:context (v/sentex kb (v/assert kb s (at t)))))
          _      (put! (list 'weather Rain) '(DatetimeRangeFn "2000-01-01T00:00:00" "2000-06-30T23:59:59"))
          _      (put! (list 'holiday Feast) '(DatetimeRangeFn "2000-04-01T00:00:00" "2000-09-30T23:59:59"))
          small  (put! (list 'weather Fog) (instant 2000 5 3))
          beside (put! (list 'weather Mist) (instant 2000 5 9))
          tms    (reasoning/tms kb)
          placed (fn [] (into {} (map (fn [sx] [(:context sx) (count (jtms/supports tms (:id sx)))]))
                              (filter #(v/believed? kb (:id %))
                                      (v/sentexes-matching kb (list gloomyOn Feast Rain) '?ctx))))
          sees   (fn [k] (true? (v/ask? kb (list gloomyOn Feast Rain) k)))]
      (is (= {small 1 beside 1} (placed)) "one conclusion in each small slice")
      (let [h     (v/assert kb (list 'weather Wide) (at '(MonthFn 2000 5)))
            wide  (:context (v/sentex kb h))]
        (is (= {wide 1} (placed)) "the wider slice holds it alone")
        (is (= [true true] [(sees small) (sees beside)]))
        (v/retract! kb h)
        (is (= {small 1 beside 1} (placed)) "and gives it back when it is collected")
        (is (= [true true] [(sees small) (sees beside)]))))))

(defn- range-of [m1 m2]
  (list 'DatetimeRangeFn (format "2000-%02d-01T00:00:00" m1) (format "2000-%02d-28T23:59:59" m2)))

(defn- proofs
  "The proofs the KB holds of the believed `sentence`, by context: each as the set of the
  sentences of its antecedent facts."
  [kb sentence]
  (let [tms (reasoning/tms kb)]
    (into {} (for [sx    (v/sentexes-matching kb sentence '?ctx)
                   :when (v/believed? kb (:id sx))]
               [(:context sx)
                (into #{} (map (fn [jid]
                                 (into #{} (comp (keep #(v/sentex kb %)) (map :sentence)
                                                 (filter #(#{'weather 'holiday 'forecast} (first %))))
                                       (:antecedents (jtms/justification tms jid)))))
                      (jtms/supports tms (:id sx)))]))))

(tu/deftest-kb one-proof-is-held-at-each-widest-slice-it-reaches
  ;; Two slices that do not contain each other both hold the May slice, so the proof belongs
  ;; at both.  A slice around the pair takes it from both.
  (doseq [first-gone [0 1]]
    (tu/with-terms [gloomyOn Rain Feast Fog Mist Haze Murk]
      (let [at    (declare-slices! kb gloomyOn)
            put!  (fn [s t] (v/assert kb s (at t)))
            place #(:context (v/sentex kb %))
            _     (put! (list 'weather Rain) (range-of 1 6))
            _     (put! (list 'holiday Feast) (range-of 4 9))
            may   (place (put! (list 'weather Fog) (range-of 5 5)))
            goal  (list gloomyOn Feast Rain)
            where #(set (keys (proofs kb goal)))
            sees  #(true? (v/ask? kb goal may))
            _     (is (= #{may} (where)))
            hs    [(put! (list 'weather Mist) (range-of 4 5)) (put! (list 'weather Haze) (range-of 5 6))]
            [s1 s2] (map place hs)]
        (testing (str "the slice removed first: " first-gone)
          (is (= [#{s1 s2} true] [(where) (sees)]) "at both, and no longer in May")
          (let [h (put! (list 'weather Murk) (range-of 4 6))]
            (is (= [#{(place h)} true] [(where) (sees)]) "a slice around both takes it from both")
            (v/retract! kb h)
            (is (= [#{s1 s2} true] [(where) (sees)]) "and gives it back to both"))
          (v/retract! kb (nth hs first-gone))
          (is (= [#{(nth [s1 s2] (- 1 (long first-gone)))} true] [(where) (sees)])
              "May still sees it through the slice that is left")
          (v/retract! kb (nth hs (- 1 (long first-gone))))
          (is (= [#{may} true] [(where) (sees)]) "back in May once both are gone"))))))

(tu/deftest-kb a-proof-moves-up-and-leaves-another-proof-behind
  ;; May holds the conclusion twice: from the two outer facts, and from a fact of its own that
  ;; the wider slice cannot see.  Only the first proof moves.
  (tu/with-terms [gloomyOn Rain Feast Mist]
    (let [at    (declare-slices! kb gloomyOn)
          put!  (fn [s t] (v/assert kb s (at t)))
          place #(:context (v/sentex kb %))
          _     (v/assert kb (list 'implies (list 'forecast '?h '?w) (list gloomyOn '?h '?w)) U {:direction :forward})
          _     (put! (list 'weather Rain) (range-of 1 6))
          feast (put! (list 'holiday Feast) (range-of 4 9))
          own   (list 'forecast Feast Rain)
          may   (place (put! own (range-of 5 5)))
          goal  (list gloomyOn Feast Rain)
          joint #{(list 'weather Rain) (list 'holiday Feast)}]
      (is (= {may #{joint #{own}}} (proofs kb goal)))
      (let [wide (place (put! (list 'weather Mist) (range-of 4 6)))]
        (is (= {wide #{joint} may #{#{own}}} (proofs kb goal)) "the joint proof moves, the local one stays")
        (v/retract! kb feast)
        (is (= {may #{#{own}}} (proofs kb goal)) "the local proof outlives the fact the other one needed")))))

(tu/deftest-kb the-slice-inside-two-overlapping-ones-is-where-they-meet
  ;; `meet-closure` answers a set by comparing its pairs or by one labelling pass, whichever
  ;; is the smaller; a slice inside two others is a meet by both.
  (tu/with-terms [gloomyOn Rain Feast Fog CxTmpAnchor]
    (let [at    (declare-slices! kb gloomyOn)
          put!  (fn [s t] (:context (v/sentex kb (v/assert kb s (at t)))))
          a     (put! (list 'weather Rain) '(DatetimeRangeFn "2000-01-01T00:00:00" "2000-06-30T23:59:59"))
          b     (put! (list 'holiday Feast) '(DatetimeRangeFn "2000-04-01T00:00:00" "2000-09-30T23:59:59"))
          inner (put! (list 'weather Fog) '(MonthFn 2000 5))
          tax   (reasoning/taxonomy kb)
          label @#'tax/label-meet-closure
          meets (fn []
                  (let [ran (atom 0)]
                    (with-redefs-fn {#'tax/label-meet-closure (fn [& xs] (swap! ran inc) (apply label xs))}
                      #(vector (tax/meet-closure tax [a b]) (pos? (long @ran))))))]
      (is (= #{a b inner} (label tax #{a b})) "the labelling pass alone finds the meet")
      (let [small (meets)]
        ;; three contexts are compared pair by pair while the relation has over 96 children
        (dotimes [i 100]
          (v/assert kb (list 'genlCx (symbol (str "CxTmpChild" i "Of" (name CxTmpAnchor))) CxTmpAnchor) U))
        (let [large (meets)]
          (is (= [#{a b inner} #{a b inner}] [(first small) (first large)]))
          (is (= [true false] [(second small) (second large)])
              "a small relation takes the labelling pass and a larger one compares the pairs"))))))

(tu/deftest-kb a-containment-under-a-tall-stated-chain-is-not-pruned
  ;; The stated chain above the outer slice is in place before the bound that makes the
  ;; containment, so what the engine knows of each context's height predates it.
  (tu/with-terms [gloomyOn Rain Feast Spring CxTmpReader CxTmpP CxTmpQ CxTmpT]
    (let [at    (declare-slices! kb gloomyOn)
          _     (doseq [s [(list 'time_interval Spring) (list 'startOf Spring (instant 2000 3 1))]]
                  (v/assert kb s U))
          outer (:context (v/sentex kb (v/assert kb (list 'weather Rain) (at Spring))))
          inner (:context (v/sentex kb (v/assert kb (list 'holiday Feast) (at '(MonthFn 2000 5)))))]
      (doseq [[x y] [[CxTmpReader inner] [outer CxTmpP] [CxTmpP CxTmpQ] [CxTmpQ CxTmpT]]]
        (v/assert kb (list 'genlCx x y) U))
      (is (not (v/sees? kb CxTmpReader CxTmpP)) "no containment yet")
      (v/assert kb (list 'endOf Spring (instant 2000 6 1)) U)
      (is (v/sees? kb CxTmpReader CxTmpP) "the first question after the bound arrives")
      (is (= [true true] [(v/sees? kb CxTmpReader CxTmpQ) (v/sees? kb CxTmpReader CxTmpT)]))
      (is (not (v/sees? kb CxTmpT CxTmpReader))))))

(tu/deftest-kb removing-a-reverse-path-releases-a-suppressed-containment
  ;; `outer -> Bridge -> inner` is stated before the bound that puts inner in outer, so the
  ;; containment is held off while that path stands.  It is owed once the path goes, with
  ;; the same answers as restating the bound gives.
  (tu/with-terms [gloomyOn Rain Feast Spring CxTmpBridge]
    (let [at    (declare-slices! kb gloomyOn)
          _     (v/assert kb (list 'time_interval Spring) U)
          _     (v/assert kb (list 'startOf Spring (instant 2000 3 1)) U)
          outer (:context (v/sentex kb (v/assert kb (list 'weather Rain) (at Spring))))
          inner (:context (v/sentex kb (v/assert kb (list 'holiday Feast) (at '(MonthFn 2000 5)))))
          _     (v/assert kb (list 'genlCx outer CxTmpBridge) U)
          path  (v/assert kb (list 'genlCx CxTmpBridge inner) U)
          end!  #(v/assert kb (list 'endOf Spring (instant 2000 6 1)) U)
          bound (end!)
          state #(vector (v/sees? kb outer inner) (v/sees? kb inner outer)
                         (boolean (v/ask? kb (list gloomyOn Feast Rain) inner)))]
      (is (= [true false false] (state)) "the reverse path prevents a cycle")
      (v/retract! kb path)
      (is (= [false true true] (state)) "the bound still holds, without restating it")
      (v/retract! kb bound)
      (is (= [false false false] (state)) "removing the bound withdraws containment and its conclusion")
      (end!)
      (is (= [false true true] (state)) "restating just the bound gives the same answer"))))

(defn- edges-of-nested-slices
  "The `genlCx` sentexes that storing one fact in each of `n` slices adds, slice `i` being
  everything after the `i`th day: a chain in which each slice lies in every earlier one.
  Asserts that the last slice sees the first, so a count of a family the engine never
  ordered fails."
  [kb n]
  (tu/with-terms [gloomyOn Rain]
    (let [at     (declare-slices! kb gloomyOn)
          before (v/count-with-functor kb 'genlCx)
          slice! #(:context (v/sentex kb (v/assert kb (list 'weather Rain)
                                                   (at (list 'IntervalAfterFn
                                                             (instant 2000 (inc (quot % 28)) (inc (rem % 28))))))))
          ks     (mapv slice! (range n))]
      (is (= [true false] [(v/sees? kb (peek ks) (first ks)) (v/sees? kb (first ks) (peek ks))])
          (str n " slices nest"))
      (- (v/count-with-functor kb 'genlCx) before))))

(tu/deftest-kb nested-slices-store-edges-in-proportion-to-their-number
  (let [n (edges-of-nested-slices kb 20)
        m (edges-of-nested-slices kb 40)]
    (is (<= m (+ 40 (* 5/2 n)))
        (str "20 slices stored " n " genlCx edges and 40 stored " m))
    (is (<= m 80) (str "40 slices stored " m " genlCx edges"))))

(defn- stored-pairs
  "The `[sub super]` pairs of the slices `ks` with a stored `genlCx` sentex, by handle."
  [kb ks]
  (into {} (for [a ks, b ks
                 :let [h (v/handle-of kb (list 'genlCx a b) U)]
                 :when h]
             [h [a b]])))

(defn- drawn-in
  "`[handle support]` of the believed `sentence` in the context `k`, `support` the set of
  the sentences its justifications rest on, through every chain; nil when it is not
  believed there."
  [kb sentence k]
  (let [tms (reasoning/tms kb)
        h   (v/handle-of kb sentence k)]
    (when (and h (v/believed? kb h))
      (loop [todo [h], seen #{}]
        (if-let [d (peek todo)]
          (recur (into (pop todo) (comp (mapcat #(:antecedents (jtms/justification tms %))) (remove seen))
                       (jtms/supports tms d))
                 (conj seen d))
          [h (into #{} (map #(:sentence (v/sentex kb %))) seen)])))))

(deftest a-moment-in-an-open-interval-is-seen-through-the-day-between-them
  ;; The moment lies in the open interval on the fact that such an interval has no gap, so
  ;; that pair has an edge.  The day between them gives a second way that rests on no such
  ;; fact.  A KB of its own, since the test retracts the shipped fact.
  (let [kb (tu/load-core! (tu/engine-space-kb))]
    (try
      (tu/with-terms [gloomyOn Rain Feast Between]
        (let [at     (declare-slices! kb gloomyOn)
              no-gap '(result IntervalAfterFn time_interval)
              put!   (fn [s t] (v/assert kb s (at t)))
              place  #(:context (v/sentex kb %))
              o      (place (put! (list 'weather Rain) (list 'IntervalAfterFn (instant 2000 1 1))))
              m      (place (put! (list 'holiday Feast) (instant 2000 3 15)))
              goal   (list gloomyOn Feast Rain)
              rests? (fn [s] (contains? (second (drawn-in kb goal m)) s))
              state  #(vector (v/sees? kb m o) (some? (drawn-in kb goal m)) (rests? no-gap))]
          (is (= [[m o]] (vals (stored-pairs kb [m o]))) "the moment's pair is stored")
          (is (= [true true true] (state)))
          (let [h-day (put! (list 'weather Between) '(DayFn 2000 3 15))
                ks    [m (place h-day) o]]
            (is (= [[m o]] (vals (stored-pairs kb ks))) "and neither pair of the day is")
            (v/retract! kb (v/handle-of kb no-gap U))
            (is (= {} (stored-pairs kb ks)) "the direct edge goes with the fact")
            (is (= [true true false] (state)) "and the day still carries both")
            (v/retract! kb h-day)
            (is (= [false false false] (state)) "the last way goes with the day"))))
      (finally (v/close! kb)))))

(defn- excepted-slices!
  "Three nested slices of a fresh function, a conclusion drawn in the inner one from a fact
  in the outer, and an `except` on the one pair those two make.  Returns the contexts, the
  goal and the handles."
  [kb gloomy rain feast fog]
  (let [at    (declare-slices! kb gloomy)
        place (fn [s t] (:context (v/sentex kb (v/assert kb s (at t)))))
        outer (place (list 'weather rain) '(YearFn 2000))
        mid   (place (list 'weather fog) '(MonthFn 2000 5))
        side  (place (list 'holiday feast) (range-of 2 3))
        order (list 'contextArgSubrelation (first (at 0)) 2 'subintervalOf)]
    {:outer outer :mid mid :side side :ks [outer mid side] :goal (list gloomy feast rain)
     :order (v/handle-of kb order U)
     :drawn (v/handle-of kb (list gloomy feast rain) side)
     :except (v/assert kb (list 'except (list 'genlCx side outer)) U)}))

(deftest an-except-names-a-pair-the-index-orders
  ;; saved and opened again, once recovered from its records and once from its image
  (tu/with-snapshot-platform
    (doseq [backend [:disk-log :disk-snapshot]]
      (tu/with-terms [gloomyOn Rain Feast Fog]
        (let [dir   (tu/tmpdir "vaelii-excepted-pair-")
              open  #(v/open-kb {:backend backend :dir dir})
              state (fn [k {:keys [outer mid side goal]}]
                      [(v/sees? k side outer) (v/sees? k mid outer) (true? (v/ask? k goal side))])]
          (try
            (let [kb     (open)
                  {:keys [outer side ks drawn except] :as m} (excepted-slices! kb gloomyOn Rain Feast Fog)
                  before (stored-pairs kb ks)]
              (is (some? drawn))
              (is (= [[side outer]] (vals before)) "the pair the except names has a handle, and no other")
              (is (not (jtms/premise? (reasoning/tms kb) (first (keys before)))) "computed, not stated")
              (is (= [false true false] (state kb m)))
              (v/close! kb)
              (let [k (open)]
                (try
                  (testing backend
                    (is (= before (stored-pairs k ks)) "the same handle once reopened")
                    (is (= [false true false] (state k m)))
                    (v/retract! k except)
                    (is (= before (stored-pairs k ks)) "the handle outlives the except")
                    (is (= [true true true] (state k m)) "and the conclusion is back")
                    (v/assert k (list 'except (list 'genlCx side outer)) U)
                    (is (= [false true false] (state k m)) "and rests on the edge, which a second one hides"))
                  (finally (v/close! k)))))
            (finally (tu/rm-rf! dir))))))))

(tu/deftest-kb an-excepted-pair-goes-with-the-declaration-it-was-computed-from
  (tu/with-terms [gloomyOn Rain Feast Fog]
    (let [{:keys [outer side ks goal order except]} (excepted-slices! kb gloomyOn Rain Feast Fog)
          state #(vector (v/sees? kb side outer) (drawn-in kb goal side) (stored-pairs kb ks))]
      (v/retract! kb order)
      (is (= [false nil {}] (state)))
      (v/retract! kb except)
      (is (= [false nil {}] (state)) "nothing is left for the except to have hidden"))))

(tu/deftest-kb a-pair-two-declarations-order-keeps-its-conclusion-while-one-stands
  ;; The two times' own bounds put the month in the year by `subintervalOf`, and a stated fact
  ;; puts it there by `subtimeOf`.
  (tu/with-terms [gloomyOn Rain Feast]
    (let [at     (declare-slices! kb gloomyOn)
          f      (first (at 0))
          order  #(list 'contextArgSubrelation f 2 %)
          within '(subtimeOf (MonthFn 2000 5) (YearFn 2000))
          _      (v/assert kb within U)
          _      (v/assert kb (list 'weather Rain) (at '(YearFn 2000)))
          k      (:context (v/sentex kb (v/assert kb (list 'holiday Feast) (at '(MonthFn 2000 5)))))
          drawn  #(drawn-in kb (list gloomyOn Feast Rain) k)
          orders (fn [[_ support]] (into #{} (filter support) (map order '[subintervalOf subtimeOf])))
          h      (first (drawn))]
      (is (= #{(order 'subintervalOf) (order 'subtimeOf)} (orders (drawn))))
      (v/retract! kb (v/handle-of kb (order 'subintervalOf) U))
      (is (= [h #{(order 'subtimeOf)}] [(first (drawn)) (orders (drawn))]) "it stays, on the other declaration")
      (is (contains? (second (drawn)) within))
      (v/retract! kb (v/handle-of kb (order 'subtimeOf) U))
      (is (nil? (drawn)) "and goes with that one"))))

(tu/deftest-kb two-slices-ordered-both-ways-see-neither-each-other-nor-past
  ;; The month lies in the range by their bounds, and a stated fact puts the range in the
  ;; month.  `Past` is stated above the range, so the month sees it through that pair alone.
  (doseq [fact-last? [false true]]
    (tu/with-terms [gloomyOn Rain Feast CxTmpPast]
      (let [at    (declare-slices! kb gloomyOn)
            span  '(DatetimeRangeFn "1999-01-01T00:00:00" "2001-12-31T00:00:00")
            fact  (list 'subtimeOf span '(MonthFn 2000 2))
            state! #(v/assert kb fact U)
            early (when-not fact-last? (state!))
            put!  (fn [s t] (:context (v/sentex kb (v/assert kb s (at t)))))
            wide  (put! (list 'weather Rain) span)
            _     (v/assert kb (list 'genlCx wide CxTmpPast) U)
            month (put! (list 'holiday Feast) '(MonthFn 2000 2))
            both? #(boolean (some->> (v/handle-of kb (apply list 'contextsOrderedBothWays (sort [wide month])) U)
                                     (v/believed? kb)))
            state #(vector (v/sees? kb month wide) (v/sees? kb wide month) (v/sees? kb month CxTmpPast)
                           (true? (v/ask? kb (list gloomyOn Feast Rain) month)) (both?))
            one   [true false true true false]
            apart [false false false false true]]
        (testing (str "the fact arrives last: " fact-last?)
          (when fact-last? (is (= one (state)) "the bounds alone"))
          (let [h (or early (state!))]
            (is (= apart (state)) "ordered both ways")
            (v/retract! kb h)
            (is (= one (state)) "the fact retracted")
            (state!)
            (is (= apart (state)) "and restated")
            (let [no (v/assert kb (list 'not fact) U {:strength :monotonic})]
              (is (= one (state)) "the fact defeated")
              (v/retract! kb no)
              (is (= apart (state)) "and the defeat retracted"))
            (v/retract! kb (v/handle-of kb fact U))))))))

(tu/deftest-kb an-except-of-an-order-frees-no-reader-from-another-except
  ;; March lies in the open slice by `subintervalOf`, and that slice's own `except` hides the
  ;; `subtimeOf` order March sees the target by.  Hiding `subintervalOf` from everyone hides
  ;; the open slice too, and March still reads under its `except`.
  (doseq [open-first? [true false]]
    (tu/with-terms [gloomyOn Rain]
      (let [at     (declare-slices! kb gloomyOn)
            f      (first (at 0))
            order  #(v/sentex-handle (v/handle-of kb (list 'contextArgSubrelation f 2 %) U))
            put!   (fn [t] (:context (v/sentex kb (v/assert kb (list 'weather Rain) (at t)))))
            span   '(DatetimeRangeFn "1999-01-02T00:00:00" "2000-01-02T00:00:00")
            open   (list 'IntervalBeforeFn (instant 1999 6 1))
            _      (v/assert kb (list 'subtimeOf span '(DayFn 2001 1 1)) U)
            target (put! '(DayFn 2001 1 1))
            _      (put! span)
            march  (put! '(MonthFn 1999 3))
            later  (put! '(MonthFn 1999 9))
            opened (put! open)
            hide   {:open #(v/assert kb (list 'except (order 'subtimeOf)) (at open))
                    :all  #(v/assert kb (list 'except (order 'subintervalOf)) U)}
            state  #(mapv (fn [[a b]] (v/sees? kb a b)) [[march target] [later target] [march opened]])
            steps  (if open-first? [:open :all] [:all :open])]
        (testing (str "the open slice's except first: " open-first?)
          (is (= [true true true] (state)))
          (let [h1 ((hide (first steps)))]
            (is (= (if open-first? [false true true] [true true false]) (state)))
            (let [h2     ((hide (second steps)))
                  [o a]  (if open-first? [h1 h2] [h2 h1])]
              (is (= [false true false] (state)) "both")
              (v/retract! kb a)
              (is (= [false true true] (state)) "the order is back for everyone, and the open slice's except stands")
              (v/retract! kb o)
              (is (= [true true true] (state)) "neither"))))))))
