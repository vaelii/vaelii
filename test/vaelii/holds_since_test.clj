;; SPDX-License-Identifier: SSPL-1.0
;; Copyright © 2026 Vaelii LLC and the Vaelii contributors.
(ns vaelii.holds-since-test
  "How long a fluent has held without a break: CxChange's holdsSinceThrough, holdsSince and
  holdsFor over time.txt's observedThrough.  holdsSince names the moment a fluent's
  unbroken stretch began, and holdsFor bounds the stretch's length from below.  The
  stretch's open end is the fluent's observation watermark, the latest clock reading on
  the moment observedThrough names.  The narrative is CxChange's: happens, initiates and
  terminates.  Every fluent, event, moment and context below is a fixture."
  (:require [clojure.test :refer [is testing use-fixtures]]
            [vaelii.core :as v]
            [vaelii.impl.plan :as plan]
            [vaelii.impl.provers :as provers]
            [vaelii.test-util :as tu]))

(use-fixtures :each
  (tu/neutral-fresh
   #(doto (tu/empty-kb)
      (tu/load-core-with! '[[CxChange "middle"]]))))

(def ^:private record
  "The fixture context the narrative and the readings are stated in.  It sees CxChange."
  'CxLampRecordExample)

(def ^:private opts {:max-depth 8})

(defn- lamp-kb!
  "The reasoners the day count reads, the fixture record, a lamp being lit as the fluent,
  and the moment the lamp's narrative is observed through."
  [kb]
  (v/add-reasoner kb :calendar :point :metric-time :tightest-start-bound)
  (v/assert kb (list 'context record) 'CxUniverse)
  (v/assert kb (list 'genlCx record 'CxChange) 'CxUniverse)
  (doseq [s '[(fluent LampLitExample)
              (time_point LampObservedUntilExample)
              (observedThrough LampLitExample LampObservedUntilExample)]]
    (v/assert kb s record)))

(defn- midnight [[y m d]] (list 'InstantFn y m d 0 0 0))

(defn- switched-on! [kb event day]
  (v/assert kb (list 'happens event (midnight day)) record)
  (v/assert kb (list 'initiates event 'LampLitExample (midnight day)) record))

(defn- switched-off! [kb event day]
  (v/assert kb (list 'happens event (midnight day)) record)
  (v/assert kb (list 'terminates event 'LampLitExample (midnight day)) record))

(defn- observed-through!
  "The observer's reading: the lamp's narrative is stated in full through midnight on
  `day`."
  [kb day]
  (v/assert kb (list 'instantNotBefore 'LampObservedUntilExample (midnight day)) record))

(defn- holds?
  "Whether `argue` proves `s` in the fixture record, over the test's KB."
  [s] (= :true (:verdict (v/argue tu/*kb* s record opts))))

(defn- since? [day] (holds? (list 'holdsSince 'LampLitExample (midnight day))))

(defn- for-days? [days]
  (holds? (list 'holdsFor 'LampLitExample (list 'QuantityFn days 'Day))))

(tu/deftest-kb a-fluent-holds-since-its-initiation-through-the-watermark
  (lamp-kb! kb)
  (switched-on! kb 'SwitchOnExample [2026 1 1])
  (observed-through! kb [2026 1 11])
  (testing "the lamp holds since the moment it was initiated, and since no other moment"
    (is (since? [2026 1 1]))
    (is (not (since? [2026 1 2]))))
  (testing "the lamp holds for the time from its initiation to the watermark"
    (is (for-days? 10))
    (is (not (for-days? 11))))
  (testing "the lamp is lit at a moment between"
    (is (holds? (list 'holdsAt 'LampLitExample (midnight [2026 1 5]))))))

(tu/deftest-kb an-interruption-restarts-the-stretch
  (lamp-kb! kb)
  (switched-on! kb 'SwitchOnExample [2026 1 1])
  (switched-off! kb 'SwitchOffExample [2026 1 5])
  (switched-on! kb 'SwitchOnAgainExample [2026 1 7])
  (observed-through! kb [2026 1 11])
  (testing "the stretch before the interruption does not reach the watermark"
    (is (not (since? [2026 1 1])))
    (is (since? [2026 1 7])))
  (testing "the stretch's length counts from the restart"
    (is (for-days? 4))
    (is (not (for-days? 5)))))

(tu/deftest-kb an-event-that-ends-and-starts-the-fluent-at-once-restarts-it
  (lamp-kb! kb)
  (switched-on! kb 'SwitchOnExample [2026 1 1])
  (switched-off! kb 'FlickerExample [2026 1 6])
  (v/assert kb (list 'initiates 'FlickerExample 'LampLitExample (midnight [2026 1 6])) record)
  (observed-through! kb [2026 1 11])
  (is (not (since? [2026 1 1])))
  (is (since? [2026 1 6]))
  (is (for-days? 5))
  (is (not (for-days? 6))))

(tu/deftest-kb an-end-at-the-watermark-ends-the-stretch
  (lamp-kb! kb)
  (switched-on! kb 'SwitchOnExample [2026 1 1])
  (switched-off! kb 'SwitchOffExample [2026 1 11])
  (observed-through! kb [2026 1 11])
  (is (not (since? [2026 1 1])))
  (is (not (for-days? 0))))

(tu/deftest-kb the-open-end-stops-at-the-watermark
  (lamp-kb! kb)
  (switched-on! kb 'SwitchOnExample [2026 1 1])
  (observed-through! kb [2026 1 11])
  (doseq [s '[(time_point ClockExample)
              (instantNotBefore ClockExample (InstantFn 2026 1 20 0 0 0))
              (instantNotBefore ClockExample (InstantFn 2026 1 30 0 0 0))
              (happens UnrelatedEventExample (InstantFn 2026 1 25 0 0 0))]]
    (v/assert kb s record))
  (testing "a stalled watermark keeps the count flat while the clock advances"
    (is (for-days? 10))
    (is (not (for-days? 11)))
    (is (not (for-days? 29))))
  (testing "the watermark advancing moves the count"
    (observed-through! kb [2026 1 21])
    (is (for-days? 20))
    (is (not (for-days? 21)))))

(tu/deftest-kb a-fluent-nobody-observes-has-no-stretch
  (lamp-kb! kb)
  (doseq [s '[(fluent OtherLampLitExample)
              (happens OtherSwitchOnExample (InstantFn 2026 1 1 0 0 0))
              (initiates OtherSwitchOnExample OtherLampLitExample (InstantFn 2026 1 1 0 0 0))]]
    (v/assert kb s record))
  (observed-through! kb [2026 1 11])
  (is (not (holds? '(holdsSince OtherLampLitExample (InstantFn 2026 1 1 0 0 0)))))
  (is (not (holds? '(holdsFor OtherLampLitExample (QuantityFn 0 Day))))))

(tu/deftest-kb holds-for-is-exact-on-the-boundary-day-and-not-before
  (lamp-kb! kb)
  (switched-on! kb 'SwitchOnExample [2026 1 1])
  (observed-through! kb [2026 4 1])
  (testing "90 days on, the lamp holds for 90 days and not 91"
    (is (for-days? 90))
    (is (not (for-days? 91))))
  (observed-through! kb [2026 4 2])
  (testing "91 days on, the lamp holds for 91 days and not 92"
    (is (for-days? 91))
    (is (not (for-days? 92)))))

(defn- refusal
  "The :type assert throws for `sentence` in `context`, or :stored when assert stores it."
  [kb sentence context]
  (try (v/assert kb sentence context) :stored
       (catch clojure.lang.ExceptionInfo e (:type (ex-data e)))))

(tu/deftest-kb a-terminator-derived-from-the-fluents-own-length-is-refused
  (lamp-kb! kb)
  (switched-on! kb 'SwitchOnExample [2026 1 1])
  (observed-through! kb [2026 1 11])
  (is (= :not-stratified
         (refusal kb '(set/backwardRule
                       (implies (and (holdsFor ?run (QuantityFn 7 Day))
                                     (happens AuditExample ?audited))
                                (terminates AuditExample ?run ?audited)))
                  record)))
  (testing "the refused rule stores nothing, and the stretch is counted as before"
    (is (for-days? 10))))

(tu/deftest-kb an-equality-derived-from-a-stretch-is-refused
  ;; holdsSinceThrough negates instantAtOrBefore, which is reflexive, and a stored merge
  ;; of two moments makes instantAtOrBefore true of them
  (lamp-kb! kb)
  (doseq [stretch '[(holdsSinceThrough ?run ?since ?watermark)
                    (holdsSince ?run ?since)
                    (holdsFor ?run ?duration)]]
    (is (= :not-stratified
           (refusal kb (list 'set/forwardRule
                             (list 'implies stretch '(equals ?run LampMarkExample)))
                    record))
        (pr-str stretch))))

(tu/deftest-kb a-terminator-at-a-moment-instantEqual-to-the-start-leaves-the-stretch-unbroken
  ;; the default registry alone, no :point, over moments no calendar names
  (v/add-reasoner kb :tightest-start-bound)
  (v/assert kb (list 'context record) 'CxUniverse)
  (v/assert kb (list 'genlCx record 'CxChange) 'CxUniverse)
  (doseq [s '[(fluent LampLitExample)
              (time_point LampOnAtExample) (time_point LampAskedAtExample)
              (time_point LampWatermarkExample) (time_point LampObservedUntilExample)
              (time_point LampOffAtExample)
              (instantBefore LampOnAtExample LampAskedAtExample)
              (instantBefore LampAskedAtExample LampWatermarkExample)
              (instantNotAfter LampOnAtExample LampWatermarkExample)
              (observedThrough LampLitExample LampObservedUntilExample)
              (instantNotBefore LampObservedUntilExample LampWatermarkExample)
              (happens SwitchOnExample LampOnAtExample)
              (initiates SwitchOnExample LampLitExample LampOnAtExample)
              (happens SwitchOffExample LampOffAtExample)
              (terminates SwitchOffExample LampLitExample LampOffAtExample)
              (instantEqual LampOffAtExample LampOnAtExample)]]
    (v/assert kb s record))
  (testing "instantEqual places the terminator at the start, outside the span"
    (is (holds? '(holdsSinceThrough LampLitExample LampOnAtExample LampWatermarkExample)))
    (is (= true (v/query? kb '(holdsAt LampLitExample LampAskedAtExample) record {:max-depth 4})))))

(tu/deftest-kb a-terminator-derived-from-independent-facts-counts
  (lamp-kb! kb)
  (switched-on! kb 'SwitchOnExample [2026 1 1])
  (observed-through! kb [2026 1 11])
  (tu/with-terms [power_cut]
    (v/assert kb (list 'genl power_cut 'event) record)
    (is (= :stored
           (refusal kb (list 'set/forwardRule
                             (list 'implies (list 'and (list power_cut '?cut) '(happens ?cut ?when))
                                   '(terminates ?cut LampLitExample ?when)))
                    record)))
    (is (for-days? 10) "control: before the cut, the stretch runs from 1 January")
    (v/assert kb (list power_cut 'PowerCutExample) record)
    (v/assert kb '(happens PowerCutExample (InstantFn 2026 1 6 0 0 0)) record)
    (is (not (since? [2026 1 1])))
    (is (not (for-days? 0)))))

(tu/deftest-kb a-terminator-past-the-watermark-is-not-yet-observed
  (lamp-kb! kb)
  (switched-on! kb 'SwitchOnExample [2026 1 1])
  (switched-off! kb 'SwitchOffExample [2026 1 20])
  (observed-through! kb [2026 1 11])
  (testing "the stretch runs to the watermark, and not past it"
    (is (since? [2026 1 1]))
    (is (for-days? 10))
    (is (not (for-days? 11))))
  (testing "the watermark passing the switch-off ends the stretch"
    (observed-through! kb [2026 1 21])
    (is (not (since? [2026 1 1])))
    (is (not (for-days? 0)))))

(tu/deftest-kb an-initiation-past-the-watermark-starts-no-stretch-yet
  (lamp-kb! kb)
  (switched-on! kb 'SwitchOnExample [2026 1 20])
  (observed-through! kb [2026 1 11])
  (testing "no stretch from a moment past the watermark"
    (is (not (since? [2026 1 20])))
    (is (not (for-days? 0))))
  (testing "a reading past the switch-on starts the stretch"
    (observed-through! kb [2026 1 21])
    (is (since? [2026 1 20]))
    (is (for-days? 1))
    (is (not (for-days? 2)))))

(tu/deftest-kb an-observed-fluent-with-no-reading-has-no-stretch
  (lamp-kb! kb)
  (switched-on! kb 'SwitchOnExample [2026 1 1])
  (is (not (since? [2026 1 1])))
  (is (not (for-days? 0)))
  (testing "control: the first reading gives the stretch"
    (observed-through! kb [2026 1 11])
    (is (for-days? 10))))

(defn- also-observed-through!
  "A second observer's moment for the lamp, with the second observer's reading at midnight
  on `day`."
  [kb day]
  (doseq [s (list '(time_point LampObservedLaterExample)
                  '(observedThrough LampLitExample LampObservedLaterExample)
                  (list 'instantNotBefore 'LampObservedLaterExample (midnight day)))]
    (v/assert kb s record)))

(tu/deftest-kb a-stretch-is-measured-to-the-watermark-that-proves-it
  (lamp-kb! kb)
  (switched-on! kb 'SwitchOnExample [2026 1 1])
  (switched-off! kb 'SwitchOffExample [2026 1 7])
  (observed-through! kb [2026 1 5])
  (also-observed-through! kb [2026 1 11])
  (testing "the 5 January watermark proves the stretch from 1 January"
    (is (since? [2026 1 1]))
    (is (for-days? 4)))
  (testing "the stretch's length is not read from the 11 January watermark"
    (is (not (for-days? 5)))
    (is (not (for-days? 10)))))

(tu/deftest-kb a-stretch-reaching-the-later-watermark-is-measured-to-it
  (lamp-kb! kb)
  (switched-on! kb 'SwitchOnExample [2026 1 1])
  (observed-through! kb [2026 1 5])
  (also-observed-through! kb [2026 1 11])
  (is (since? [2026 1 1]))
  (is (for-days? 10))
  (is (not (for-days? 11))))

(tu/deftest-kb a-terminator-at-the-start-spelled-another-way-does-not-end-the-stretch
  (lamp-kb! kb)
  (switched-on! kb 'SwitchOnExample [2026 1 1])
  (v/assert kb '(happens SwitchOffExample (StartFn (DayFn 2026 1 6))) record)
  (v/assert kb '(terminates SwitchOffExample LampLitExample (StartFn (DayFn 2026 1 6))) record)
  (switched-on! kb 'SwitchOnAgainExample [2026 1 6])
  (observed-through! kb [2026 1 11])
  (testing "the two spellings: not provably equal, provably different, and ordered"
    (is (not (holds? (list 'equals '(StartFn (DayFn 2026 1 6)) (midnight [2026 1 6])))))
    (is (holds? (list 'different '(StartFn (DayFn 2026 1 6)) (midnight [2026 1 6]))))
    (is (holds? (list 'instantNotAfter '(StartFn (DayFn 2026 1 6)) (midnight [2026 1 6])))))
  (testing "the stretch runs from the new start"
    (is (not (since? [2026 1 1])))
    (is (since? [2026 1 6]))
    (is (for-days? 5))))

(tu/deftest-kb a-terminator-at-an-indeterminate-moment-ends-the-stretch
  (tu/with-entailing
    (lamp-kb! kb)
    (switched-on! kb 'SwitchOnExample [2026 1 1])
    (doseq [s '[(time_point SomeMomentExample) (indeterminate_term SomeMomentExample)
                (happens SwitchOffExample SomeMomentExample)
                (terminates SwitchOffExample LampLitExample SomeMomentExample)]]
      (v/assert kb s record))
    (observed-through! kb [2026 1 11])
    (testing "the terminator's moment is neither equal to nor different from the start"
      (is (not (holds? (list 'equals 'SomeMomentExample (midnight [2026 1 1])))))
      (is (not (holds? (list 'different 'SomeMomentExample (midnight [2026 1 1]))))))
    (testing "the stretch is not concluded"
      (is (not (since? [2026 1 1])))
      (is (not (for-days? 0))))))

(tu/deftest-kb the-cost-planner-answers-the-stretch-rules
  (lamp-kb! kb)
  (switched-on! kb 'SwitchOnExample [2026 1 1])
  (observed-through! kb [2026 1 11])
  (testing "the open start-bound question waits for the literal binding its input"
    (let [bound (list 'tightestStartBoundOf '?moment '?watermark)
          seen  (list 'observedThrough 'LampLitExample '?moment)
          eo    (provers/registry-est-override kb record)]
      (is (= provers/deferred-est (provers/est-goal kb bound record)))
      (doseq [ranked? [true false]]
        (binding [plan/*enabled* ranked?]
          (is (= [seen bound] (plan/order kb [bound seen] record {:est-override eo})))))))
  (testing "a calendar term in the goal does not hide the deferred estimate"
    (let [w     (midnight [2026 1 11])
          bound (list 'tightestStartBoundOf '?moment w)
          seen  (list 'observedThrough 'LampLitExample '?moment)]
      (is (= provers/deferred-est (provers/est-goal kb bound record)))
      (doseq [ranked? [true false]]
        (binding [plan/*enabled* ranked?]
          (is (= [{'?moment 'LampObservedUntilExample}]
                 (v/query kb [seen bound] record {:max-depth 1})))))))
  (testing "so the stretch rules answer with the planner on and off"
    (doseq [ranked? [true false]]
      (binding [plan/*enabled* ranked?]
        (is (since? [2026 1 1]))
        (is (for-days? 10))))))
