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
            [vaelii.test-util :as tu]))

;; Each test runs its conjunctions in written order.  With the cost planner on, a join of
;; a stored literal and a prover-answered literal that reads the stored literal's binding
;; answers nothing: (holdsSinceThrough ?fluent ?since ?watermark) is empty with the
;; planner on and answers in written order.  The rules state the stretch in its natural
;; form (docs/oe-principles.md, "ontology over quirk"), so the tests bind the planner off
;; rather than reorder or pad the rules.
(use-fixtures :each
  (let [fixture (tu/neutral-fresh
                 #(doto (tu/empty-kb)
                    (tu/load-core-with! '[[CxChange "middle"]])))]
    (fn [f] (binding [plan/*enabled* false] (fixture f)))))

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
  ;; The lamp is switched on at midnight on 1 January and its narrative is observed through
  ;; midnight on 11 January: the lamp has held since 1 January, for 10 days.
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
  ;; On 1 January, off 5 January, on again 7 January, observed through 11 January: the
  ;; unbroken stretch began on 7 January and has lasted 4 days.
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
  ;; One event on 6 January ends the lamp's stretch and starts a new one at that instant:
  ;; the stretch runs from 6 January.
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
  ;; Switched off at the instant the narrative is observed through: at the watermark the
  ;; lamp is no longer lit, so no stretch reaches the watermark.
  (lamp-kb! kb)
  (switched-on! kb 'SwitchOnExample [2026 1 1])
  (switched-off! kb 'SwitchOffExample [2026 1 11])
  (observed-through! kb [2026 1 11])
  (is (not (since? [2026 1 1])))
  (is (not (for-days? 0))))

(tu/deftest-kb the-open-end-stops-at-the-watermark
  ;; The lamp's narrative is observed through 11 January and no further.  A clock reading
  ;; on another moment reaches 30 January, and an unrelated event happens on 25 January.
  ;; The stretch is measured to the watermark, so the stretch's length stays at 10 days.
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
  ;; A second lamp is switched on, and no observedThrough fact names it.  Nothing says how
  ;; far the second lamp's narrative is complete, so no stretch is concluded.
  (lamp-kb! kb)
  (doseq [s '[(fluent OtherLampLitExample)
              (happens OtherSwitchOnExample (InstantFn 2026 1 1 0 0 0))
              (initiates OtherSwitchOnExample OtherLampLitExample (InstantFn 2026 1 1 0 0 0))]]
    (v/assert kb s record))
  (observed-through! kb [2026 1 11])
  (is (not (holds? '(holdsSince OtherLampLitExample (InstantFn 2026 1 1 0 0 0)))))
  (is (not (holds? '(holdsFor OtherLampLitExample (QuantityFn 0 Day))))))

(tu/deftest-kb holds-for-is-exact-on-the-boundary-day-and-not-before
  ;; Switched on at midnight on 1 January.  Observed through midnight on 1 April, 90 days
  ;; on, and then through midnight on 2 April, 91 days on.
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
  ;; A long run triggers an audit, and the audit interrupts the run.  The terminator would
  ;; rest on holdsFor, which rests on the absence of a terminator.  The rule closes a cycle
  ;; through negation, and assert refuses the rule.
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

(tu/deftest-kb a-terminator-derived-from-independent-facts-counts
  ;; A rule concludes that a power cut switches the lamp off.  The rule reads only facts
  ;; that do not rest on the lamp's stretch, so assert admits the rule, and the cut
  ;; interrupts the stretch.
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
  ;; Switched on 1 January and off 20 January, observed through 11 January.  Up to the
  ;; watermark nothing ended the stretch, so the stretch is 10 days long.  Once the
  ;; watermark passes the switch-off, no stretch reaches the watermark.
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
  ;; Switched on 20 January, observed through 11 January: the switch-on is past the
  ;; watermark, so no stretch is concluded until a reading reaches the switch-on.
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
  ;; observedThrough names the lamp's moment, and no reading on the moment is stated.  The
  ;; narrative is complete up to no known moment, so no stretch is concluded.
  (lamp-kb! kb)
  (switched-on! kb 'SwitchOnExample [2026 1 1])
  (is (not (since? [2026 1 1])))
  (is (not (for-days? 0)))
  (testing "control: the first reading gives the stretch"
    (observed-through! kb [2026 1 11])
    (is (for-days? 10))))

;; ---- a fluent observed through two moments -----------------------------------------

(defn- also-observed-through!
  "A second observer's moment for the lamp, with the second observer's reading at midnight
  on `day`."
  [kb day]
  (doseq [s (list '(time_point LampObservedLaterExample)
                  '(observedThrough LampLitExample LampObservedLaterExample)
                  (list 'instantNotBefore 'LampObservedLaterExample (midnight day)))]
    (v/assert kb s record)))

(tu/deftest-kb a-stretch-is-measured-to-the-watermark-that-proves-it
  ;; On 1 January and off 7 January.  One moment's watermark is 5 January, before the
  ;; switch-off, and a second moment's watermark is 11 January, after the switch-off.  The
  ;; 5 January watermark proves the stretch from 1 January, 4 days long.  The 11 January
  ;; watermark sees the switch-off, so no stretch from 1 January reaches the 11 January
  ;; watermark, and holdsFor does not measure the stretch to 11 January.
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
  ;; Control: on 1 January and never off, with watermarks at 5 and 11 January.  The
  ;; stretch from 1 January reaches both, and the 11 January watermark measures the
  ;; stretch at 10 days.
  (lamp-kb! kb)
  (switched-on! kb 'SwitchOnExample [2026 1 1])
  (observed-through! kb [2026 1 5])
  (also-observed-through! kb [2026 1 11])
  (is (since? [2026 1 1]))
  (is (for-days? 10))
  (is (not (for-days? 11))))

;; ---- a terminator at the stretch's own start ---------------------------------------

(tu/deftest-kb a-terminator-at-the-start-spelled-another-way-does-not-end-the-stretch
  ;; The lamp is switched off at (StartFn (DayFn 2026 1 6)) and switched on again at
  ;; (InstantFn 2026 1 6 0 0 0), the same instant.  The calendar orders the two spellings
  ;; with instantNotAfter, which places the switch-off at or before the new stretch's
  ;; start, so the stretch runs from 6 January.  equals does not relate the two spellings,
  ;; and different calls them different.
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
  ;; The lamp is switched off at a moment the narrative does not determine.  Nothing
  ;; places that moment outside the stretch, so the moment may lie inside the stretch, and
  ;; the stretch is not concluded.  Neither equals nor different is provable of an
  ;; indeterminate_term, so (unknown (equals ...)) counts the terminator and
  ;; (different ...) would not.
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
    (is (not (for-days? 0)))))

;; ---- an order over calendar moments in a forward join ------------------------------

(tu/deftest-kb a-forward-rule-orders-two-calendar-moments-beside-the-point-network
  ;; lamp-kb! registers the point network beside the calendar clock.  A forward rule
  ;; orders two events by the calendar moments happens dates them at.  The rule stores its
  ;; conclusion in the one order the calendar gives, through time.txt's lazy-forward rule
  ;; that reads the order off the temporal distance between the two moments.
  (lamp-kb! kb)
  (switched-on! kb 'SwitchOnExample [2026 1 1])
  (switched-off! kb 'SwitchOffExample [2026 1 5])
  (tu/with-terms [happensBefore]
    (doseq [s (list (list 'binary_predicate happensBefore)
                    (list 'arg happensBefore 1 'event) (list 'arg happensBefore 2 'event)
                    (list 'set/forwardRule
                          (list 'implies '(and (happens ?earlier ?earlierAt) (happens ?later ?laterAt)
                                               (instantBefore ?earlierAt ?laterAt))
                                (list happensBefore '?earlier '?later))))]
      (v/assert kb s record))
    (is (= '[{?earlier SwitchOnExample ?later SwitchOffExample}]
           (v/query kb (list 'stored (list happensBefore '?earlier '?later)) record opts)))))
