;; SPDX-License-Identifier: SSPL-1.0
;; Copyright © 2026 Vaelii LLC and the Vaelii contributors.
(ns vaelii.operational-test
  "operational, busted and permabusted (abstract.txt): which state a thing is in at a
  time, which argument positions need which state, and that an arg constraint naming a
  state concludes it in the tuple's slice only.  Each triad is one kind's cases: an
  organism alive, dead and past its end; a ship seaworthy, wrecked and scrapped; a
  process running, a zombie and reaped.  The relations are the test's own, declared per
  test, and every individual and relation is a temporary."
  (:require [clojure.test :refer [is testing use-fixtures]]
            [vaelii.core :as v]
            [vaelii.test-util :as tu]))

(use-fixtures :once (tu/loaded tu/load-starter!))
(use-fixtures :each (tu/neutral))

(def ^:private U 'CxUniverse)

(defn- slice
  "The time slice of `monad` at `time`."
  [monad time]
  (list 'CxTimeFn monad time))

(defn- day
  "The slice of `monad` on 2031-03-`d`.  3 March 2031 is a Monday."
  [monad d]
  (slice monad (list 'DayFn 2031 3 d)))

(defn- from
  "The slice of `monad` from noon on 2031-03-`d` on, with no end."
  [monad d]
  (slice monad (list 'IntervalAfterFn (list 'InstantFn 2031 3 d 12 0 0))))

(defn- refusal
  "`:ok` when `try-assert` takes `sentence` in `context`, else the refusal's type and
  violation."
  [kb sentence context]
  (try (v/try-assert kb sentence context) :ok
       (catch clojure.lang.ExceptionInfo e
         (select-keys (ex-data e) [:type :violation]))))

(def ^:private diachronic-clash {:type :definitional-clash :violation :diachronic})

(defn- clashes-naming
  "The contradictions and conflicts whose sentence names `term`."
  [kb term]
  (filter #(some #{term} (tree-seq seqable? seq (:sentence %)))
          (concat (v/contradictions kb) (v/conflicts kb))))

(defn- relation!
  "Declare `r` a time-varying binary relation in `context`, each `[n type]` of `args` an
  arg constraint, and each position in `bounded` one whose argument's existence bounds a
  tuple.  `context` sees every type `args` names."
  [kb context r args bounded]
  (v/assert kb (list 'binary_predicate r) context)
  (v/assert kb (list 'time_varying_relation r) context)
  (doseq [[n t] args] (v/assert kb (list 'arg r n t) context))
  (doseq [n bounded] (v/assert kb (list 'existenceBoundedInArg r n) context)))

(defn- exists-until!
  "State that `x` began to exist on 2031-01-01 and ceased to exist on 2031-03-`d`."
  [kb x d monad]
  (v/assert kb (list 'startDate x '(DayFn 2031 1 1)) monad)
  (v/assert kb (list 'endDate x (list 'DayFn 2031 3 d)) monad))

;; ---- the declarations ------------------------------------------------------

(tu/deftest-kb the-three-states-are-time-varying-and-permabusted-is-stable-once-true
  (testing "operational and busted change and change back"
    (is (true? (v/ask? kb '(time_varying_relation operational) U)))
    (is (true? (v/ask? kb '(time_varying_relation busted) U)))
    (is (true? (v/ask? kb '(not (stable_once_false operational)) U)))
    (is (true? (v/ask? kb '(not (stable_once_true busted)) U))))
  (testing "permabusted is a busted that stays true once true"
    (is (true? (v/ask? kb '(stable_once_true permabusted) U)))
    (is (true? (v/genl? kb 'permabusted 'busted))))
  (testing "each is causal, and alive and dead are placed under them"
    (doseq [t '[operational busted permabusted]]
      (is (true? (v/genl? kb t 'causal)) (str t " is causal")))
    (is (true? (v/genl? kb 'alive 'operational)))
    (is (true? (v/genl? kb 'dead 'permabusted)))
    (is (not (v/genl? kb 'operational 'organism)) "a ship is operational and no organism")))

(tu/deftest-kb an-operational-organism-is-alive
  (tu/with-terms [CxStory Kit Rock]
    (v/assert kb (list 'genlCx CxStory U) U)
    (v/assert kb (list 'human Kit) CxStory)
    (v/assert kb (list 'operational Kit) CxStory)
    (is (true? (v/ask? kb (list 'alive Kit) CxStory)) "the intersection concludes alive")
    (testing "and a living organism is operational"
      (tu/with-terms [Lee]
        (v/assert kb (list 'alive Lee) CxStory)
        (is (true? (v/ask? kb (list 'operational Lee) CxStory)))))))

;; ---- never both at one time ----------------------------------------------

(tu/deftest-kb operational-and-busted-never-hold-of-one-thing-at-one-time
  (tu/with-terms [CxStory Car Van Bus]
    (v/assert kb (list 'genlCx CxStory U) U)
    (doseq [x [Car Van Bus]] (v/assert kb (list 'vehicle x) CxStory))
    (testing "the positive control: a car broken on Monday and repaired by Wednesday is each in turn"
      (v/assert kb (list 'busted Car) (day CxStory 3))
      (v/assert kb (list 'operational Car) (day CxStory 5))
      (is (true? (v/ask? kb (list 'busted Car) (day CxStory 3))))
      (is (true? (v/ask? kb (list 'operational Car) (day CxStory 5))))
      (is (empty? (clashes-naming kb Car))))
    (testing "operational and busted on one day clash"
      (v/assert kb (list 'operational Van) (day CxStory 3))
      (is (= diachronic-clash (refusal kb (list 'busted Van) (day CxStory 3)))))
    (testing "and so do operational and permabusted, through the genl edge"
      (v/assert kb (list 'permabusted Bus) (from CxStory 4))
      (is (= diachronic-clash (refusal kb (list 'operational Bus) (day CxStory 5))))
      (is (= :ok (refusal kb (list 'operational Bus) (day CxStory 3)))
          "the day before it broke for good, it ran"))))

(tu/deftest-kb a-living-organism-and-a-dead-one-are-never-one-thing-at-one-time
  (tu/with-terms [CxStory Kit]
    (v/assert kb (list 'genlCx CxStory U) U)
    (v/assert kb (list 'human Kit) CxStory)
    (v/assert kb (list 'alive Kit) (day CxStory 3))
    (is (= diachronic-clash (refusal kb (list 'dead Kit) (day CxStory 3))))
    (is (= :ok (refusal kb (list 'dead Kit) (from CxStory 4))))))

(tu/deftest-kb permabusted-holds-at-every-later-time-it-is-stated-from
  ;; stable_once_true has no rule, so permabusted is stated in a slice with no end.
  (tu/with-terms [CxStory Wreck]
    (v/assert kb (list 'genlCx CxStory U) U)
    (v/assert kb (list 'vehicle Wreck) CxStory)
    (v/assert kb (list 'operational Wreck) (day CxStory 3))
    (v/assert kb (list 'permabusted Wreck) (from CxStory 4))
    (testing "every later day sees it busted, and none sees it operational"
      (doseq [d [5 10 28]]
        (is (true? (v/ask? kb (list 'busted Wreck) (day CxStory d))) (str "day " d))
        (is (= diachronic-clash (refusal kb (list 'operational Wreck) (day CxStory d)))
            (str "day " d))))
    (testing "the positive control: before it was wrecked it was operational, and not busted"
      (is (true? (v/ask? kb (list 'operational Wreck) (day CxStory 3))))
      (is (not (v/ask? kb (list 'busted Wreck) (day CxStory 3)))))))

;; ---- the triads ------------------------------------------------------------

(tu/deftest-kb an-organism-alive-dead-and-not-existing
  ;; drives needs operational, pats existence, and namedAfter neither.
  (tu/with-terms [CxStory drives pats namedAfter Kit Ash Cab Street]
    (v/assert kb (list 'genlCx CxStory U) U)
    (relation! kb U drives [[1 'person] [1 'operational] [2 'vehicle] [2 'operational]] [1 2])
    (relation! kb U pats [[1 'person] [2 'animal]] [1 2])
    (v/assert kb (list 'binary_predicate namedAfter) U)
    (v/assert kb (list 'human Kit) CxStory)
    (v/assert kb (list 'human Ash) CxStory)
    (v/assert kb (list 'vehicle Cab) CxStory)
    (exists-until! kb Kit 10 CxStory)
    (v/assert kb (list 'dead Kit) (from CxStory 4))
    (testing "alive on Monday: Kit drives, and the driver slot concludes Kit alive then"
      (v/assert kb (list drives Kit Cab) (day CxStory 3))
      (is (true? (v/ask? kb (list drives Kit Cab) (day CxStory 3))))
      (is (true? (v/ask? kb (list 'alive Kit) (day CxStory 3)))))
    (testing "dead on Wednesday: Kit can be patted and named after, and cannot drive"
      (v/assert kb (list pats Ash Kit) (day CxStory 5))
      (v/assert kb (list namedAfter Street Kit) (day CxStory 5))
      (is (true? (v/ask? kb (list pats Ash Kit) (day CxStory 5))))
      (is (true? (v/ask? kb (list namedAfter Street Kit) (day CxStory 5))))
      (is (= diachronic-clash (refusal kb (list drives Kit Cab) (day CxStory 5)))))
    (testing "not existing after 10 March: Kit is patted by nobody, and still named after"
      (v/assert kb (list pats Ash Kit) (day CxStory 12))
      (v/assert kb (list namedAfter Street Kit) (day CxStory 12))
      (is (not (v/ask? kb (list pats Ash Kit) (day CxStory 12))))
      (is (true? (v/ask? kb (list namedAfter Street Kit) (day CxStory 12)))))
    (is (empty? (clashes-naming kb Kit)))))

(tu/deftest-kb a-ship-seaworthy-wrecked-and-scrapped
  ;; tows needs the tug operational and the tow existing; bangsOn the hull existing.
  (tu/with-terms [CxStory tows bangsOn Tug Wreck Scrapped Diver]
    (v/assert kb (list 'genlCx CxStory U) U)
    (relation! kb U tows [[1 'vehicle] [1 'operational] [2 'vehicle]] [1 2])
    (relation! kb U bangsOn [[1 'person] [2 'vehicle]] [1 2])
    (doseq [x [Tug Wreck Scrapped]] (v/assert kb (list 'vehicle x) CxStory))
    (v/assert kb (list 'human Diver) CxStory)
    (v/assert kb (list 'operational Tug) (day CxStory 5))
    (v/assert kb (list 'permabusted Wreck) (from CxStory 1))
    (v/assert kb (list 'permabusted Scrapped) (from CxStory 1))
    (exists-until! kb Scrapped 8 CxStory)
    (testing "the seaworthy tug tows the wreck"
      (v/assert kb (list tows Tug Wreck) (day CxStory 5))
      (is (true? (v/ask? kb (list tows Tug Wreck) (day CxStory 5)))))
    (testing "the wreck tows nothing: the same two ships, swapped, clash"
      (is (= diachronic-clash (refusal kb (list tows Wreck Tug) (day CxStory 5)))))
    (testing "a diver bangs on the hull while the ship exists, and not after it is scrapped"
      (v/assert kb (list bangsOn Diver Scrapped) (day CxStory 5))
      (v/assert kb (list bangsOn Diver Scrapped) (day CxStory 12))
      (is (true? (v/ask? kb (list bangsOn Diver Scrapped) (day CxStory 5))))
      (is (not (v/ask? kb (list bangsOn Diver Scrapped) (day CxStory 12)))))
    (testing "the scrapped ship stays permabusted after it ceases to exist"
      (is (true? (v/ask? kb (list 'permabusted Scrapped) (day CxStory 12)))))
    (is (empty? (clashes-naming kb Wreck)))))

(tu/deftest-kb a-process-running-a-zombie-and-reaped
  ;; The child position needs a permabusted process that still exists.
  (tu/with-terms [CxStory collectsExitStatus Shell Running Zombie]
    (v/assert kb (list 'genlCx CxStory 'CxTra) U)
    (relation! kb 'CxTra collectsExitStatus
               [[1 'running_software] [1 'operational] [2 'running_software] [2 'permabusted]]
               [1 2])
    (doseq [x [Shell Running Zombie]] (v/assert kb (list 'running_software x) CxStory))
    (v/assert kb (list 'operational Shell) (from CxStory 1))
    (v/assert kb (list 'operational Running) (from CxStory 1))
    (v/assert kb (list 'permabusted Zombie) (from CxStory 4))
    (exists-until! kb Zombie 6 CxStory)
    (testing "the zombie's exit status is collected while it exists"
      (v/assert kb (list collectsExitStatus Shell Zombie) (day CxStory 6))
      (is (true? (v/ask? kb (list collectsExitStatus Shell Zombie) (day CxStory 6)))))
    (testing "a running process has no exit status to collect"
      (is (= diachronic-clash (refusal kb (list collectsExitStatus Shell Running) (day CxStory 6)))))
    (testing "a reaped process has none either: it no longer exists"
      (v/assert kb (list collectsExitStatus Shell Zombie) (day CxStory 9))
      (is (not (v/ask? kb (list collectsExitStatus Shell Zombie) (day CxStory 9)))))
    (testing "the reaped process stays permabusted after it ceases to exist"
      (is (true? (v/ask? kb (list 'permabusted Zombie) (day CxStory 9)))))
    (is (empty? (clashes-naming kb Zombie)))))

;; ---- the time an argument type takes ----------------------------------------

(tu/deftest-kb a-late-entry-concludes-the-driver-alive-on-the-day-of-the-drive-only
  ;; Kit drove on Monday and died on Tuesday; the drive is entered after the death.
  (tu/with-terms [CxStory drives namedAfter Kit Cab Street]
    (v/assert kb (list 'genlCx CxStory 'CxWell) U)
    (relation! kb U drives [[1 'person] [1 'operational] [2 'vehicle] [2 'operational]] [])
    (v/assert kb (list 'binary_predicate namedAfter) U)
    (v/assert kb (list 'human Kit) CxStory)
    (v/assert kb (list 'vehicle Cab) CxStory)
    (v/assert kb (list 'dead Kit) (from CxStory 4))
    (is (= :ok (refusal kb (list drives Kit Cab) (day CxStory 3))) "the late entry is taken")
    (testing "Monday: the drive is believed and Kit was alive and operational"
      (is (true? (v/ask? kb (list drives Kit Cab) (day CxStory 3))))
      (is (true? (v/ask? kb (list 'operational Kit) (day CxStory 3))))
      (is (true? (v/ask? kb (list 'alive Kit) (day CxStory 3)))))
    (testing "Wednesday: Kit is dead, and not alive"
      (is (true? (v/ask? kb (list 'dead Kit) (day CxStory 5))))
      (is (not (v/ask? kb (list 'alive Kit) (day CxStory 5))))
      (is (not (v/ask? kb (list 'operational Kit) (day CxStory 5)))))
    (testing "the control: on Wednesday a street is named after Kit, and a drive is refused"
      (is (= :ok (refusal kb (list namedAfter Street Kit) (day CxStory 5))))
      (is (= diachronic-clash (refusal kb (list drives Kit Cab) (day CxStory 5)))))
    (is (empty? (clashes-naming kb Kit)))))

;; ---- CxBiology's alive default ----------------------------------------------

(tu/deftest-kb a-permabusted-organism-no-fact-states-dead-is-not-alive
  ;; CxBiology's default and denial read busted; dead's converse rule is inert.
  (tu/with-terms [CxStory Mo]
    (v/assert kb (list 'genlCx CxStory 'CxWell) U)
    (v/assert kb (list 'human Mo) CxStory)
    (v/assert kb (list 'permabusted Mo) (from CxStory 4))
    (testing "the positive control: before it was busted, the default concludes it alive"
      (is (true? (v/ask? kb (list 'alive Mo) (day CxStory 3)))))
    (testing "busted for good, it is not alive, and nothing clashes"
      (is (not (v/ask? kb (list 'alive Mo) (day CxStory 5))))
      (is (true? (v/ask? kb (list 'not (list 'alive Mo)) (day CxStory 5))))
      (is (empty? (clashes-naming kb Mo))))))

(tu/deftest-kb a-busted-organism-is-not-alive
  ;; An organism busted at a time is permabusted then (life.txt), so the fixture states
  ;; it busted from day 5 with no end.
  (tu/with-terms [CxStory Lee]
    (v/assert kb (list 'genlCx CxStory 'CxWell) U)
    (v/assert kb (list 'human Lee) CxStory)
    (v/assert kb (list 'busted Lee) (from CxStory 5))
    (is (true? (v/ask? kb (list 'alive Lee) (day CxStory 3))) "the positive control")
    (is (true? (v/ask? kb (list 'not (list 'alive Lee)) (day CxStory 6))))
    (is (true? (v/ask? kb (list 'not (list 'alive Lee)) (day CxStory 9))))
    (is (empty? (clashes-naming kb Lee)))))

(tu/deftest-kb ^:red an-organism-busted-on-one-day-is-not-alive-later
  ;; vaelii#391: the rule concluding permabusted of a busted organism is inert, so an
  ;; organism stated busted on one day only is concluded alive again the next day.
  (tu/with-terms [CxStory Lee]
    (v/assert kb (list 'genlCx CxStory 'CxWell) U)
    (v/assert kb (list 'human Lee) CxStory)
    (v/assert kb (list 'busted Lee) (day CxStory 5))
    (is (true? (v/ask? kb (list 'alive Lee) (day CxStory 3))) "the positive control")
    (is (true? (v/ask? kb (list 'permabusted Lee) (day CxStory 6))))
    (is (not (v/ask? kb (list 'alive Lee) (day CxStory 6))))))

(tu/deftest-kb an-organism-past-its-end-with-no-death-stated-under-the-alive-default
  ;; The default's alive stays visible past endDate (the bound reads time-invariant
  ;; types only); this holds what the bound reaches, and that nothing clashes.
  (tu/with-terms [CxStory drives pats Kit Ash Cab]
    (v/assert kb (list 'genlCx CxStory 'CxWell) U)
    (relation! kb U drives [[1 'person] [1 'operational] [2 'vehicle] [2 'operational]] [1 2])
    (relation! kb U pats [[1 'person] [2 'animal]] [1 2])
    (v/assert kb (list 'human Kit) CxStory)
    (v/assert kb (list 'human Ash) CxStory)
    (v/assert kb (list 'vehicle Cab) CxStory)
    (exists-until! kb Kit 10 CxStory)
    (is (= :ok (refusal kb (list drives Kit Cab) (day CxStory 5))) "the positive control")
    (is (true? (v/ask? kb (list 'alive Kit) (day CxStory 5))))
    (v/assert kb (list pats Ash Kit) (day CxStory 12))
    (is (not (v/ask? kb (list pats Ash Kit) (day CxStory 12))) "a tuple past Kit's end is defeated")
    (is (not (v/ask? kb (list 'human Kit) (day CxStory 12))) "and so is the bounded kind")
    (is (empty? (clashes-naming kb Kit)))))

(tu/deftest-kb ^:red an-organism-past-its-end-is-not-alive
  ;; vaelii#390: no existence bound reads a time-varying unary type, so the default's
  ;; alive, and operational through the intersection, are still concluded past endDate.
  (tu/with-terms [CxStory Kit]
    (v/assert kb (list 'genlCx CxStory 'CxWell) U)
    (v/assert kb (list 'human Kit) CxStory)
    (exists-until! kb Kit 10 CxStory)
    (is (true? (v/ask? kb (list 'alive Kit) (day CxStory 5))) "the positive control")
    (is (not (v/ask? kb (list 'alive Kit) (day CxStory 12))))
    (is (not (v/ask? kb (list 'operational Kit) (day CxStory 12))))))
