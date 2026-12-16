;; SPDX-License-Identifier: SSPL-1.0
;; Copyright © 2026 Vaelii LLC and the Vaelii contributors.
(ns vaelii.time-varying-arg-type-test
  "Per-slice verdicts for a fact and its time-varying arg type, by the relation's rigidity kind."
  (:require [clojure.test :refer [is testing use-fixtures]]
            [vaelii.core :as v]
            [vaelii.test-util :as tu]))

(use-fixtures :each (tu/neutral-fresh
                     #(doto (tu/empty-kb)
                        (tu/load-core-with! '[[CxChange "middle"] [CxRealWorld "middle"]]))))

(def ^:private U 'CxUniverse)

(defn- slice
  "The time-sliced context `(CxTimeFn CxMonad time)`."
  [time]
  (list 'CxTimeFn 'CxMonad time))

(def ^:private s1 (slice '(DatetimeFn "2040")))
(def ^:private s1-month (slice '(MonthFn 2040 6)))
(def ^:private s2 (slice '(DatetimeFn "1800")))

(def ^:private readers
  "The contexts each test reads from, keyed by the name a verdict map reports."
  {:s1 s1 :s1-month s1-month :s2 s2 :monad 'CxMonad})

(defn- verdicts
  "`argue`'s verdict for `sentence` from each of `readers`."
  [kb sentence]
  (into {} (map (fn [[k cx]] [k (:verdict (v/argue kb sentence cx))])) readers))

(defn- declare-fixture!
  "Declare `relation` binary over time-varying `awake_t` and rigid `seat_t`, of kind `kind-sentence`."
  [kb awake_t seat_t relation kind-sentence]
  (v/assert kb '(genlCx CxMonad CxWell) U)
  (v/assert kb (list 'unary_predicate awake_t) U)
  (v/assert kb (list 'genl awake_t 'person) U)
  (v/assert kb (list 'time_varying_relation awake_t) U)
  (v/assert kb (list 'unary_predicate seat_t) U)
  (v/assert kb (list 'genl seat_t 'furniture) U)
  (v/assert kb (list 'time_invariant_relation seat_t) U)
  (v/assert kb (list 'binary_predicate relation) U)
  (v/assert kb kind-sentence U)
  (v/assert kb (list 'arg relation 1 awake_t) U)
  (v/assert kb (list 'arg relation 2 seat_t) U))

(def ^:private in-s1-only
  {:s1 :true :s1-month :true :s2 :unknown :monad :unknown})

(def ^:private everywhere
  {:s1 :true :s1-month :true :s2 :true :monad :true})

(tu/deftest-kb a-time-varying-relation-concludes-its-time-varying-arg-type-in-the-facts-slice-only
  (tu/with-terms [awake_t seat_t holdsSeat FixturePerson FixtureSeat]
    (declare-fixture! kb awake_t seat_t holdsSeat (list 'time_varying_relation holdsSeat))
    (v/assert kb (list holdsSeat FixturePerson FixtureSeat) s1)
    (testing "the relation is time-varying and not eternal"
      (is (true? (v/ask? kb (list 'time_varying_relation holdsSeat) U)))
      (is (not (v/ask? kb (list 'eternal_predicate holdsSeat) U))))
    (testing "the fact holds in its slice and the month under it, and nowhere else"
      (is (= in-s1-only (verdicts kb (list holdsSeat FixturePerson FixtureSeat)))))
    (testing "the time-varying arg type is concluded in the fact's slice only"
      (is (= in-s1-only (verdicts kb (list awake_t FixturePerson)))))))

(tu/deftest-kb a-time-invariant-relation-that-is-not-eternal-concludes-its-arg-type-in-the-facts-slice-only
  (tu/with-terms [awake_t seat_t foundedSeat FixturePerson FixtureSeat]
    (declare-fixture! kb awake_t seat_t foundedSeat (list 'time_invariant_relation foundedSeat))
    (v/assert kb (list foundedSeat FixturePerson FixtureSeat) s1)
    (testing "the relation is time-invariant and not eternal"
      (is (true? (v/ask? kb (list 'time_invariant_relation foundedSeat) U)))
      (is (not (v/ask? kb (list 'eternal_predicate foundedSeat) U))))
    (testing "the fact holds in its slice and the month under it, and nowhere else"
      (is (= in-s1-only (verdicts kb (list foundedSeat FixturePerson FixtureSeat)))))
    (testing "the time-varying arg type is concluded in the fact's slice only"
      (is (= in-s1-only (verdicts kb (list awake_t FixturePerson)))))))

(tu/deftest-kb an-eternal-relation-concludes-its-time-varying-arg-type-in-every-slice
  (tu/with-terms [awake_t seat_t designedSeat FixturePerson FixtureSeat]
    (declare-fixture! kb awake_t seat_t designedSeat (list 'eternal_predicate designedSeat))
    (v/assert kb (list designedSeat FixturePerson FixtureSeat) s1)
    (testing "the relation is eternal, and so time-invariant"
      (is (true? (v/ask? kb (list 'eternal_predicate designedSeat) U)))
      (is (true? (v/ask? kb (list 'time_invariant_relation designedSeat) U))))
    (testing "the fact is copied into the monad, so every slice of the monad sees it"
      (is (= everywhere (verdicts kb (list designedSeat FixturePerson FixtureSeat)))))
    (testing "the time-varying arg type is concluded in the monad, so it holds in a disjoint year"
      (is (= everywhere (verdicts kb (list awake_t FixturePerson)))))))

;; A fact stated in the unsliced monad holds in every slice of it, whatever the relation's
;; rigidity kind, so the concluded type does too.  A time-invariant fact needs no slice,
;; so the monad is where it is stated.  A time-varying fact keeps its conclusion in one
;; slice only when it is stated in that slice.

(tu/deftest-kb a-time-invariant-fact-stated-unsliced-concludes-its-arg-type-in-every-slice
  (tu/with-terms [awake_t seat_t foundedSeat FixturePerson FixtureSeat]
    (declare-fixture! kb awake_t seat_t foundedSeat (list 'time_invariant_relation foundedSeat))
    (v/assert kb (list foundedSeat FixturePerson FixtureSeat) 'CxMonad)
    (is (= everywhere (verdicts kb (list awake_t FixturePerson))))))

(tu/deftest-kb a-time-varying-fact-stated-unsliced-concludes-its-arg-type-in-every-slice
  (tu/with-terms [awake_t seat_t holdsSeat FixturePerson FixtureSeat]
    (declare-fixture! kb awake_t seat_t holdsSeat (list 'time_varying_relation holdsSeat))
    (v/assert kb (list holdsSeat FixturePerson FixtureSeat) 'CxMonad)
    (is (= everywhere (verdicts kb (list awake_t FixturePerson))))))

;; A time-agnostic relation can have an eternal spec, as unqualified parentOf has genetic
;; parentOf.  A fact of the spec stated in one slice is copied into the monad, genl
;; concludes the agnostic relation there, and the agnostic relation's arg type follows.
(tu/deftest-kb a-time-agnostic-relations-arg-type-spreads-through-an-eternal-spec
  (tu/with-terms [awake_t seat_t keptSeat bornSeat FixturePerson FixtureSeat]
    (declare-fixture! kb awake_t seat_t keptSeat (list 'time_agnostic_relation keptSeat))
    (v/assert kb (list 'binary_predicate bornSeat) U)
    (v/assert kb (list 'eternal_predicate bornSeat) U)
    (v/assert kb (list 'genl bornSeat keptSeat) U)
    (v/assert kb (list bornSeat FixturePerson FixtureSeat) s1)
    (testing "the general relation is time-agnostic and its spec eternal"
      (is (true? (v/ask? kb (list 'time_agnostic_relation keptSeat) U)))
      (is (true? (v/ask? kb (list 'eternal_predicate bornSeat) U))))
    (testing "the eternal spec's fact reaches every slice, and genl carries the general relation with it"
      (is (= everywhere (verdicts kb (list bornSeat FixturePerson FixtureSeat))))
      (is (= everywhere (verdicts kb (list keptSeat FixturePerson FixtureSeat)))))
    (testing "the time-varying arg type declared on the agnostic relation is concluded in every slice"
      (is (= everywhere (verdicts kb (list awake_t FixturePerson)))))))
