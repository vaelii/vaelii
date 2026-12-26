;; SPDX-License-Identifier: SSPL-1.0
;; Copyright © 2026 Vaelii LLC and the Vaelii contributors.
(ns vaelii.temporal-capability-test
  "Temporal reasoning, one capability per test: what works, and what ought to.

  Each test is a small demonstration named for the capability it shows.  A capability
  the engine has is asserted as it works.  A capability it ought to have and lacks is
  asserted as it ought to behave, and the test carries `^:red`: it fails today, the
  `:red` selector is the only one that runs it (project.clj, CONTRIBUTING.md §5), and
  the change that makes it pass drops the mark.  A limit the engine has on purpose is an
  ordinary test asserting the limit, and says why it is one.

  This namespace fills the gaps the existing temporal tests leave.  A capability an
  existing test already demonstrates is not repeated here.

  The vocabulary is the shipped one: `time.txt` for the interval, instant and calendar
  predicates, `core.txt` for `result`, `contextArgSubrelation` and `genlCx`, and the
  `CxChange` middle theory for the event calculus, and `CxRealWorld` for the real world,
  whose present is a time slice.  Nothing here declares a temporal predicate of its own.  `time.txt` also
  declares `CxTimeFn` and the monad vocabulary issue #181 asks for: `genlMonad`,
  `time_slice_context`, `CxTimeOfFn`/`cxTimeOf`, `CxMonadOfFn`/`cxMonadOf`
  and `TimeIntersectionFn`.  The tests
  written before it did still restate the `CxTimeFn` declarations (`declare-cxtimefn!`),
  which changes nothing the KB already believes."
  (:require [clojure.test :refer [is testing use-fixtures]]
            [vaelii.core :as v]
            [vaelii.impl.calendar :as cal]
            [vaelii.impl.checks :as checks]
            [vaelii.impl.nat :as nat]
            [vaelii.impl.nat-read :as nat-read]
            [vaelii.impl.resolution :as res]
            [vaelii.impl.timepoint :as tp]
            [vaelii.test-util :as tu]))

;; A fresh KB per test, with the upper layer, the CxChange event calculus and CxRealWorld
;; loaded and no prover registered.  Each test registers what it uses, so the opt-in tests can ask the
;; same question before and after.
;; The KB is built per test because a test registers reasoners, which a KB shared
;; across tests would keep.
(use-fixtures :each (tu/neutral-fresh
                     #(doto (tu/empty-kb)
                        (tu/load-core-with! '[[CxChange "middle"] [CxRealWorld "middle"]]))))

(def ^:private U 'CxUniverse)

(def ^:private refusal-type
  (fn [f] (tu/refusal-type f :answered)))

(defn- slice
  "The time-sliced context `(CxTimeFn monad time)`."
  ([time] (slice 'CxMonad time))
  ([monad time] (list 'CxTimeFn monad time)))

(defn- declare-cxtimefn!
  "Declare what docs/context-nat.md declares for `CxTimeFn`: its applications are
  contexts, and two of them that differ only in the time argument (position 2) are
  ordered by `subintervalOf` on it.  The calendar constructors and `DatetimeFn` are
  already `unreifiable_function` in time.txt, so the time argument stays readable.

  `CxMonad`, the default monad, is placed under CxWell, so a slice along it is a slice
  of an ordinary context and not of a bare key.  Restating a declaration the KB already
  believes changes nothing, so this stays harmless once the KB ships `CxTimeFn`."
  [kb]
  (v/assert kb '(result CxTimeFn context) U)
  (v/assert kb '(contextArgSubrelation CxTimeFn 2 subintervalOf) U)
  (v/assert kb '(genlCx CxMonad CxWell) U))

(defn- cx-of
  "The `cx/` constant the context slot of the sentex at `h` reified to."
  [kb h]
  (:context (v/sentex kb h)))

(defn- verdict
  "`argue`'s verdict for `s` read from `ctx`: `:true`, `:false`, `:unknown` or
  `:contradiction`."
  [kb s ctx]
  (:verdict (v/argue kb s ctx)))

(defn- times!
  "Reify times: make each of `intervals` a time_interval and each of `points` a
  time_point, then state each of `relations`, a vector `[R a b]`, in CxUniverse.  A
  calendar term carries its relations in its fields and a named time carries only what is
  stated, so a twin over named times states the relations its calendar original reads
  off the fields."
  [kb intervals points & relations]
  (doseq [i intervals] (v/assert kb (list 'time_interval i) U))
  (doseq [t points] (v/assert kb (list 'time_point t) U))
  (doseq [r relations] (v/assert kb (apply list r) U)))

(def ^:private M
  "The options of a `:monotonic` write: definitional evidence, the only kind a merge rests
  on (docs/reference.md, invariant 8)."
  {:strength :monotonic})

(defn- stated!
  "State each of `relations`, a vector `[R a b]`, in CxUniverse at `:monotonic` (`M`)."
  [kb & relations]
  (doseq [r relations] (v/assert kb (apply list r) U M)))

(defn- chain!
  "Make each of `points` a time_point and order each one before the next."
  [kb & points]
  (doseq [t points] (v/assert kb (list 'time_point t) U))
  (doseq [[a b] (partition 2 1 points)] (v/assert kb (list 'instantBefore a b) U)))

(defn- monads!
  "Place each of `ms` under CxWell, so each is an ordinary context and a monad."
  [kb & ms]
  (doseq [m ms] (v/assert kb (list 'genlCx m 'CxWell) U)))

;; =========================================================================
;; Context slicing — a fact asserted into a time-keyed context
;; =========================================================================

(tu/deftest-kb cxtimefn-is-declared-in-the-shipped-kb
  ;; time.txt declares `CxTimeFn`.  The other tests here restate the declarations
  ;; (declare-cxtimefn!), which changes nothing the KB already believes.
  (testing "the KB believes CxTimeFn's applications are contexts, ordered by subintervalOf on the time"
    (is (true? (v/ask? kb '(result CxTimeFn context) U)))
    (is (true? (v/ask? kb '(contextArgSubrelation CxTimeFn 2 subintervalOf) U)))))

(tu/deftest-kb a-write-into-a-time-slice-stores-in-a-cx-context
  ;; (a) The write path needs no `result` declaration.  The application in the context
  ;; slot reifies to an opaque `cx/` constant holding the time in its one calendar spelling.
  (tu/with-terms [p]
    (let [h (v/assert kb (list p) (slice '(DatetimeFn "2000")))
          k (cx-of kb h)]
      (testing "a fact written into (CxTimeFn CxMonad (DatetimeFn \"2000\")) is stored in a cx/ context"
        (is (nat-read/reified-context-symbol? k))
        (is (= [(list 'natFormula k (slice '(YearFn 2000)))]
               (map :sentence (v/sentexes-matching kb (list 'natFormula k '?e) U)))))
      (testing "and a read naming the cx/ constant answers it, with no declaration"
        (is (true? (v/ask? kb (list p) k)))))))

(tu/deftest-kb a-read-naming-a-time-slice-answers-once-cxtimefn-is-declared
  ;; (b) A read that names the application, not the constant, answers while CxUniverse
  ;; believes `(result CxTimeFn context)`.  Without a declaration such a read is refused
  ;; for :shape, naming what is missing; context_nat_test.clj's
  ;; an-undeclared-context-application-is-stored-and-refused-at-the-read shows that on a
  ;; function no KB declares, so it holds whether or not the KB ships CxTimeFn.
  (tu/with-terms [p]
    (let [ctx (slice '(DatetimeFn "2000"))]
      (v/assert kb (list p) ctx)
      (v/assert kb '(result CxTimeFn context) U)
      (testing "the read naming the application answers the fact"
        (is (true? (v/ask? kb (list p) ctx)))))))

(tu/deftest-kb a-fact-in-a-year-slice-is-visible-from-its-month
  ;; (c) With the ordering declared, the producer computes (genlCx month year) from the
  ;; two terms' fields.  Nobody asserts the edge.
  (declare-cxtimefn! kb)
  (tu/with-terms [p q]
    (let [year  (slice '(DatetimeFn "2000"))
          month (slice '(DatetimeFn "2000-01"))]
      (v/assert kb (list p) year)
      (v/assert kb (list q) month)
      (testing "a fact in (DatetimeFn \"2000\") is visible from (DatetimeFn \"2000-01\")"
        (is (true? (v/ask? kb (list p) month))))
      (testing "the month's own fact is not visible from the year"
        (is (not (v/ask? kb (list q) year)))))))

(tu/deftest-kb a-fact-in-a-named-year-slice-is-visible-from-a-named-month-inside-it
  ;; The reified twin of a-fact-in-a-year-slice-is-visible-from-its-month: two named
  ;; intervals, with the relations the calendar fields carry stated between them.  The
  ;; producer reads a stated subintervalOf, so here too nobody asserts the genlCx edge.
  (declare-cxtimefn! kb)
  (tu/with-terms [p q Y2000 Jan2000]
    (times! kb [Y2000 Jan2000] [] ['starts Jan2000 Y2000] ['subintervalOf Jan2000 Y2000])
    (let [year  (slice Y2000)
          month (slice Jan2000)]
      (v/assert kb (list p) year)
      (v/assert kb (list q) month)
      (testing "a fact in the named year is visible from the named month inside it"
        (is (true? (v/ask? kb (list p) month))))
      (testing "the month's own fact is not visible from the year"
        (is (not (v/ask? kb (list q) year)))))))

(tu/deftest-kb a-slice-nobody-wrote-into-still-inherits
  ;; A read mints nothing, so the month slice has no cx/ constant; the read sees what the
  ;; slices it would be ordered below see (docs/context-nat.md, "Write and read are
  ;; symmetric").
  (declare-cxtimefn! kb)
  (tu/with-terms [p]
    (let [year (slice '(DatetimeFn "2000"))
          jan  (slice '(DatetimeFn "2000-01"))]
      (v/assert kb (list p) year)
      (testing "the year's fact is visible from a month slice that holds no fact of its own"
        (is (true? (v/ask? kb (list p) jan)))
        (is (= :true (verdict kb (list p) jan)))))))

(tu/deftest-kb a-named-slice-nobody-wrote-into-still-inherits
  ;; The reified twin of a-slice-nobody-wrote-into-still-inherits: the month is a named
  ;; interval with a stated subintervalOf, and nobody writes into its slice.
  (declare-cxtimefn! kb)
  (tu/with-terms [p Y2000 Jan2000]
    (times! kb [Y2000 Jan2000] [] ['starts Jan2000 Y2000] ['subintervalOf Jan2000 Y2000])
    (let [year (slice Y2000)
          jan  (slice Jan2000)]
      (v/assert kb (list p) year)
      (testing "the named year's fact is visible from a named month slice that holds no fact of its own"
        (is (true? (v/ask? kb (list p) jan)))
        (is (= :true (verdict kb (list p) jan)))))))

(tu/deftest-kb an-instant-slice-nobody-wrote-into-still-inherits-from-its-year
  ;; The point twin of a-slice-nobody-wrote-into-still-inherits: the unwritten slice is
  ;; keyed by a moment of 2000 rather than by its January.
  (declare-cxtimefn! kb)
  (tu/with-terms [p]
    (let [year (slice '(DatetimeFn "2000"))
          noon (slice '(InstantFn 2000 6 1 12 0 0))]
      (v/assert kb (list p) year)
      (testing "the year's fact is visible from a moment's slice that holds no fact of its own"
        (is (true? (v/ask? kb (list p) noon)))
        (is (= :true (verdict kb (list p) noon)))))))

(tu/deftest-kb a-slice-along-a-sub-monad-nobody-wrote-into-still-inherits
  ;; The monad-dimension twin of a-slice-nobody-wrote-into-still-inherits: the unwritten
  ;; slice narrows the monad, not the time.
  (declare-cxtimefn! kb)
  (tu/with-terms [p CxSuper CxSub]
    (monads! kb CxSuper CxSub)
    (v/assert kb (list 'genlCx CxSub CxSuper) U)
    (let [sup (slice CxSuper '(DatetimeFn "2000"))
          sub (slice CxSub '(DatetimeFn "2000"))]
      (v/assert kb (list p) sup)
      (testing "the super-monad's 2000 fact is visible from the sub-monad's 2000 slice, which holds no fact of its own"
        (is (true? (v/ask? kb (list p) sub)))
        (is (= :true (verdict kb (list p) sub)))))))

(tu/deftest-kb a-fact-in-a-year-slice-holds-in-its-months-and-is-unknown-the-next-year
  ;; "Unknown" is read with `argue`: neither p nor (not p)
  ;; answers.  2001 is a sibling of 2000, so it sees nothing stated for 2000.
  (declare-cxtimefn! kb)
  (tu/with-terms [p]
    (let [y2000 (slice '(DatetimeFn "2000"))
          jan   (slice '(DatetimeFn "2000-01"))
          y2001 (slice '(DatetimeFn "2001"))]
      (v/assert kb (list p) y2000)
      ;; a fact in each of January and 2001 mints those contexts, so the reads below name
      ;; real contexts (see a-slice-nobody-wrote-into-inherits-nothing)
      (tu/with-terms [q r]
        (v/assert kb (list q) y2001)
        (v/assert kb (list r) jan)
        (testing "p stated for 2000 is true in 2000 and in January 2000"
          (is (= :true (verdict kb (list p) y2000)))
          (is (= :true (verdict kb (list p) jan))))
        (testing "and unknown in 2001: neither p nor its negation answers there"
          (is (= :unknown (verdict kb (list p) y2001)))
          (is (not (v/ask? kb (list 'not (list p)) y2001))))))))

(tu/deftest-kb a-slice-at-a-time-its-context-does-not-cover-is-refused
  (declare-cxtimefn! kb)
  (tu/with-terms [Ann CxB2000]
    (v/assert kb (list 'context CxB2000) U)
    (v/assert kb (list 'cxTimeOf CxB2000 '(YearFn 2000)) U M)
    (testing "a slice at 1800 of a context covering 2000 is an empty meet"
      (is (thrown-with-msg? clojure.lang.ExceptionInfo #"share no time"
                            (v/assert kb (list 'human Ann)
                                      (list 'CxTimeFn CxB2000 '(YearFn 1800))))))
    (testing "a slice at a time the context covers is accepted"
      (is (integer? (v/assert kb (list 'human Ann)
                              (list 'CxTimeFn CxB2000 '(MonthFn 2000 6))))))))

;; A fact of an `eternal_predicate` stated in a year slice is copied into the context the
;; slice slices (docs/contexts.md), so a sibling year sees it. Contrast
;; a-fact-in-a-year-slice-holds-in-its-months-and-is-unknown-the-next-year above, whose
;; predicate is not eternal.

(tu/deftest-kb an-eternal-fact-in-one-year-slice-holds-in-an-unrelated-year
  ;; Genetic parentOf is eternal. The unqualified predicate is agnostic. 1800 is
  ;; a sibling of 2040 under CxMonad, and sees the copy the store puts in CxMonad.
  (declare-cxtimefn! kb)
  (tu/with-terms [Ann Bob]
    (let [y2040 (slice '(DatetimeFn "2040"))
          y1800 (slice '(DatetimeFn "1800"))]
      (v/assert kb (list 'birthYearOf Ann 2000) 'CxUniverse)
      (v/assert kb (list 'birthYearOf Bob 2030) 'CxUniverse)
      (v/assert kb (list (list 'GeneticKinFn 'parentOf) Ann Bob) y2040)
      (testing "an eternal fact asserted only in 2040 is seen from the unrelated 1800 slice"
        (is (true? (v/ask? kb (list (list 'GeneticKinFn 'parentOf) Ann Bob) y1800)))))))

(defn- clashes-naming
  "The contradictions and conflicts whose sentence names `term`."
  [kb term]
  (filter #(some #{term} (tree-seq seqable? seq (:sentence %)))
          (concat (v/contradictions kb) (v/conflicts kb))))

(tu/deftest-kb diachronic-disjointness-clashes-only-in-the-slice-that-states-it
  (declare-cxtimefn! kb)
  (tu/with-terms [registered_student licensed_practitioner Orrin Wren]
    (doseq [t [registered_student licensed_practitioner]]
      (v/assert kb (list 'unary_predicate t) U)
      (v/assert kb (list 'genl t 'person) U)
      (v/assert kb (list 'time_varying_relation t) U))
    (let [before2030 (slice '(IntervalBeforeFn (InstantFn 2030 1 1 0 0 0)))
          y2035      (slice '(DatetimeFn "2035"))]
      (v/assert kb (list 'diachronicallyDisjoint registered_student licensed_practitioner)
                before2030)
      (doseq [t [registered_student licensed_practitioner]]
        (v/assert kb (list t Orrin) before2030)
        (v/assert kb (list t Wren) y2035))
      (testing "after 2030 Wren is both at once, and nothing clashes over it"
        (is (true? (v/ask? kb (list registered_student Wren) y2035)))
        (is (true? (v/ask? kb (list licensed_practitioner Wren) y2035)))
        (is (empty? (clashes-naming kb Wren))))
      (testing "before 2030 the same dual membership is a clash"
        (is (seq (clashes-naming kb Orrin)))))))

(tu/deftest-kb a-diachronic-clash-reads-the-two-memberships-times
  (declare-cxtimefn! kb)
  (tu/with-terms [stage_a stage_b Ada Tess CxBoth]
    (doseq [t [stage_a stage_b]]
      (v/assert kb (list 'unary_predicate t) U)
      (v/assert kb (list 'genl t 'person) U)
      (v/assert kb (list 'time_varying_relation t) U))
    (let [before2030 (slice '(IntervalBeforeFn (InstantFn 2030 1 1 0 0 0)))
          y2035      (slice '(DatetimeFn "2035"))
          jun2035    (slice '(MonthFn 2035 6))]
      (v/assert kb (list 'diachronicallyDisjoint stage_a stage_b) U)
      (testing "memberships in slices whose times meet clash"
        (v/assert kb (list stage_a Ada) y2035)
        (v/assert kb (list stage_b Ada) jun2035)
        (is (seq (clashes-naming kb Ada))))
      (testing (str "memberships in slices whose times do not meet do not clash, though a"
                    " stated genlCx lets one reader see both")
        (let [h1 (v/assert kb (list stage_a Tess) before2030)
              h2 (v/assert kb (list stage_b Tess) y2035)]
          (v/assert kb (list 'genlCx CxBoth (cx-of kb h1)) U)
          (v/assert kb (list 'genlCx CxBoth (cx-of kb h2)) U)
          (is (true? (v/ask? kb (list stage_a Tess) CxBoth)))
          (is (true? (v/ask? kb (list stage_b Tess) CxBoth)))
          (is (empty? (clashes-naming kb Tess))))))))

(tu/deftest-kb a-diachronic-clash-is-refused-by-try-assert
  (declare-cxtimefn! kb)
  (tu/with-terms [stage_a stage_b Ada]
    (doseq [t [stage_a stage_b]]
      (v/assert kb (list 'unary_predicate t) U)
      (v/assert kb (list 'genl t 'person) U)
      (v/assert kb (list 'time_varying_relation t) U))
    (let [y2035   (slice '(DatetimeFn "2035"))
          jun2035 (slice '(MonthFn 2035 6))]
      (v/assert kb (list 'diachronicallyDisjoint stage_a stage_b) U)
      (v/assert kb (list stage_a Ada) y2035)
      (let [e (try (v/try-assert kb (list stage_b Ada) jun2035)
                   (catch clojure.lang.ExceptionInfo e e))]
        (is (= :definitional-clash (:type (ex-data e))))
        (is (= :diachronic (:violation (ex-data e)))
            "the refusal carries the clash kind in `:violation`")))))

(defn- diachronic-scenario
  "Assert the type declarations and then `order`, a permutation of the two memberships
  and the `diachronicallyDisjoint` declaration, into `kb` in that order.  Answer the
  clash reports naming `Orrin` as `[sentence kind]` rows, then retract the permutation."
  [kb registered_student licensed_practitioner Orrin before2030 order]
  (declare-cxtimefn! kb)
  (doseq [t [registered_student licensed_practitioner]]
    (v/assert kb (list 'unary_predicate t) U)
    (v/assert kb (list 'genl t 'person) U)
    (v/assert kb (list 'time_varying_relation t) U))
  (run! #(v/assert kb % before2030) order)
  (let [rs (mapv (juxt :sentence :kind) (clashes-naming kb Orrin))]
    (run! #(v/retract! kb (v/handle-of kb % before2030)) order)
    rs))

(tu/deftest-kb a-diachronic-clash-is-the-same-in-every-arrival-order
  (tu/with-terms [registered_student licensed_practitioner Orrin]
    (let [before2030 (slice '(IntervalBeforeFn (InstantFn 2030 1 1 0 0 0)))
          decl  (list 'diachronicallyDisjoint registered_student licensed_practitioner)
          facts [(list registered_student Orrin) (list licensed_practitioner Orrin)]
          orders (tu/permutations (conj facts decl))
          outcomes (mapv #(diachronic-scenario kb registered_student licensed_practitioner
                                               Orrin before2030 %)
                         orders)]
      (is (every? #(= 1 (count %)) outcomes) "each arrival order places one clash")
      (is (apply = outcomes) "and every arrival order places the same clash")
      (testing "retracting the declaration leaves no clash"
        (run! #(v/assert kb % before2030) (conj facts decl))
        (is (seq (clashes-naming kb Orrin)))
        (v/retract! kb (v/handle-of kb decl before2030))
        (is (empty? (clashes-naming kb Orrin))))
      (testing "and so does retracting one membership"
        (v/assert kb decl before2030)
        (is (seq (clashes-naming kb Orrin)))
        (v/retract! kb (v/handle-of kb (first facts) before2030))
        (is (empty? (clashes-naming kb Orrin)))))))

(tu/deftest-kb ^:slow a-diachronic-clash-is-the-same-in-every-arrival-order-of-its-premises
  (tu/with-terms [registered_student licensed_practitioner Orrin]
    (let [before2030 (slice '(IntervalBeforeFn (InstantFn 2030 1 1 0 0 0)))
          types [(list 'unary_predicate registered_student)
                 (list 'genl registered_student 'person)
                 (list 'time_varying_relation registered_student)
                 (list 'unary_predicate licensed_practitioner)
                 (list 'genl licensed_practitioner 'person)
                 (list 'time_varying_relation licensed_practitioner)]
          core [(list 'diachronicallyDisjoint registered_student licensed_practitioner)
                (list registered_student Orrin)
                (list licensed_practitioner Orrin)]
          place (fn [s] (if (= 'diachronicallyDisjoint (first s)) before2030 U))
          rng (java.util.Random. 42)
          sampled (into [] (comp (map (fn [_] (tu/shuffled rng (into types core))))
                                 (distinct))
                        (range 24))
          orders (concat (tu/permutations core) sampled)]
      (doseq [order orders]
        (let [hs (mapv (fn [s] (v/assert kb s (place s))) order)
              rs (clashes-naming kb Orrin)]
          (is (= 1 (count rs)) (str order))
          (is (= #{:diachronic} (set (map :kind rs))) (str order))
          (run! #(v/retract! kb %) hs)))
      (is (= 30 (count orders)) "the six core orders and the 24 sampled ones"))))

(tu/deftest-kb a-diachronic-clash-needs-the-two-slices-times-to-overlap
  (declare-cxtimefn! kb)
  (v/add-prover kb (cal/calendar-prover))
  (tu/with-terms [stage_a stage_b Ada]
    (doseq [t [stage_a stage_b]]
      (v/assert kb (list 'unary_predicate t) U)
      (v/assert kb (list 'genl t 'person) U)
      (v/assert kb (list 'time_varying_relation t) U))
    (let [jun  (slice '(MonthFn 2035 6))
          jul  (slice '(MonthFn 2035 7))
          yr   (slice '(YearFn 2035))
          decl (list 'diachronicallyDisjoint stage_a stage_b)]
      (is (= (get (first (v/ask kb '(endOf (MonthFn 2035 6) ?i) U)) '?i)
             (get (first (v/ask kb '(startOf (MonthFn 2035 7) ?i) U)) '?i))
          "June ends at the moment July starts, so the two intervals meet")
      (v/assert kb decl U)
      (testing "slices whose intervals meet at an endpoint share no moment and do not clash"
        (v/assert kb (list stage_a Ada) jun)
        (let [h2 (v/assert kb (list stage_b Ada) jul)]
          (is (seq (v/sentexes-matching kb (list stage_b Ada) jul)))
          (is (empty? (clashes-naming kb Ada)))
          (v/retract! kb h2)))
      (testing "overlapping slices clash, and the report names the declaration"
        (v/assert kb (list stage_b Ada) yr)
        (let [rs (clashes-naming kb Ada)]
          (is (seq rs))
          (is (some #(some #{decl} (map :sentence (:grounds %))) rs))))
      (testing "a timeless disjoint answers diachronicallyDisjoint"
        (is (v/ask? kb '(diachronicallyDisjoint quantity situation) U))))))

(defn- declare-member-types!
  "Declare each type of `ts` a time-varying unary predicate under `person`, in `context`."
  [kb ts context]
  (doseq [t ts]
    (v/assert kb (list 'unary_predicate t) context)
    (v/assert kb (list 'genl t 'person) context)
    (v/assert kb (list 'time_varying_relation t) context)))

(defn- declare-member-fn!
  "Declare `f` a binary fluent function in `context`, and assert the moments
  `t1 < t2 < t3` as `time_point`s with the two `instantBefore` links."
  [kb f t1 t2 t3 context]
  (v/assert kb (list 'reifiable_function f) context)
  (v/assert kb (list 'result f 'fluent) context)
  (doseq [t [t1 t2 t3]] (v/assert kb (list 'time_point t) context))
  (doseq [[a b] [[t1 t2] [t2 t3]]] (v/assert kb (list 'instantBefore a b) context)))

(tu/deftest-kb a-membership-fluent-clash-reads-the-two-types-at-one-moment
  (tu/with-terms [MemberFn Ada stage_a stage_b Freeze Thaw ThreeOClock FourOClock FiveOClock]
    (let [W 'CxWell]
      (declare-member-types! kb [stage_a stage_b] W)
      (v/assert kb (list 'diachronicallyDisjoint stage_a stage_b) W)
      (declare-member-fn! kb MemberFn ThreeOClock FourOClock FiveOClock W)
      (v/assert kb (list 'happens Freeze ThreeOClock) W)
      (v/assert kb (list 'initiates Freeze (list MemberFn Ada stage_a) ThreeOClock) W)
      (testing "the first type holds from three, and the second joins it at four"
        (v/assert kb (list 'happens Thaw FourOClock) W)
        (v/assert kb (list 'initiates Thaw (list MemberFn Ada stage_b) FourOClock) W)
        (let [vs (v/membership-fluent-violations kb MemberFn W)]
          (is (= #{{:function MemberFn :subject Ada :instant FiveOClock
                    :types #{stage_a stage_b} :kind :diachronic}}
                 vs))
          (is (= {MemberFn vs} (v/all-membership-fluent-violations kb W))))))))

(tu/deftest-kb a-membership-fluent-ended-where-the-other-begins-is-no-clash
  (tu/with-terms [MemberFn Ada stage_a stage_b Freeze Thaw ThreeOClock FourOClock FiveOClock]
    (let [W 'CxWell]
      (declare-member-types! kb [stage_a stage_b] W)
      (v/assert kb (list 'diachronicallyDisjoint stage_a stage_b) W)
      (declare-member-fn! kb MemberFn ThreeOClock FourOClock FiveOClock W)
      (v/assert kb (list 'happens Freeze ThreeOClock) W)
      (v/assert kb (list 'initiates Freeze (list MemberFn Ada stage_a) ThreeOClock) W)
      (testing "the first type ends where the second begins, so no moment carries both"
        (v/assert kb (list 'happens Thaw FourOClock) W)
        (v/assert kb (list 'terminates Thaw (list MemberFn Ada stage_a) FourOClock) W)
        (v/assert kb (list 'initiates Thaw (list MemberFn Ada stage_b) FourOClock) W)
        (is (empty? (v/membership-fluent-violations kb MemberFn W)))
        (is (= {} (v/all-membership-fluent-violations kb W)))))))

(tu/deftest-kb the-states-of-matter-separation-is-a-membership-fluent-clash
  (tu/with-terms [PhaseFn Portion Freeze Thaw ThreeOClock FourOClock FiveOClock]
    (let [W 'CxWell]
      (is (true? (v/ask? kb '(diachronicallyDisjoint solid liquid) W)))
      (is (not (v/disjoint? kb 'solid 'liquid W)) "a portion changes phase and goes on existing")
      (declare-member-fn! kb PhaseFn ThreeOClock FourOClock FiveOClock W)
      (v/assert kb (list 'happens Freeze ThreeOClock) W)
      (v/assert kb (list 'initiates Freeze (list PhaseFn Portion 'solid) ThreeOClock) W)
      (testing "a portion still solid when liquid starts holds both at once"
        (v/assert kb (list 'happens Thaw FourOClock) W)
        (v/assert kb (list 'initiates Thaw (list PhaseFn Portion 'liquid) FourOClock) W)
        (is (= #{{:function PhaseFn :subject Portion :instant FiveOClock
                  :types #{'solid 'liquid} :kind :diachronic}}
               (v/membership-fluent-violations kb PhaseFn W))))
      (testing "ending the solid state where the liquid one begins leaves no clash"
        (v/assert kb (list 'terminates Thaw (list PhaseFn Portion 'solid) FourOClock) W)
        (is (empty? (v/membership-fluent-violations kb PhaseFn W)))))))

(tu/deftest-kb a-membership-fluent-clash-is-the-same-in-two-arrival-orders
  (tu/with-terms [MemberFn Ada stage_a stage_b Freeze Thaw ThreeOClock FourOClock FiveOClock]
    (let [W 'CxWell
          expected #{{:function MemberFn :subject Ada :instant FiveOClock
                      :types #{stage_a stage_b} :kind :diachronic}}
          premises [(list 'happens Freeze ThreeOClock)
                    (list 'initiates Freeze (list MemberFn Ada stage_a) ThreeOClock)
                    (list 'happens Thaw FourOClock)
                    (list 'initiates Thaw (list MemberFn Ada stage_b) FourOClock)
                    (list 'diachronicallyDisjoint stage_a stage_b)
                    (list 'instantBefore ThreeOClock FourOClock)
                    (list 'instantBefore FourOClock FiveOClock)]]
      (declare-member-types! kb [stage_a stage_b] W)
      (v/assert kb (list 'reifiable_function MemberFn) W)
      (v/assert kb (list 'result MemberFn 'fluent) W)
      (doseq [t [ThreeOClock FourOClock FiveOClock]] (v/assert kb (list 'time_point t) W))
      (doseq [order [premises (reverse premises)]]
        (let [hs (mapv #(v/assert kb % W) order)]
          (try
            (is (= expected (v/membership-fluent-violations kb MemberFn W)) (str order))
            (finally (run! #(v/retract! kb %) hs))))))))

(tu/deftest-kb ^:slow a-membership-fluent-clash-is-the-same-in-sampled-arrival-orders
  (tu/with-terms [MemberFn Ada stage_a stage_b Freeze Thaw ThreeOClock FourOClock FiveOClock]
    (let [W 'CxWell
          expected #{{:function MemberFn :subject Ada :instant FiveOClock
                      :types #{stage_a stage_b} :kind :diachronic}}
          decl  (list 'diachronicallyDisjoint stage_a stage_b)
          h1    (list 'happens Freeze ThreeOClock)
          i1    (list 'initiates Freeze (list MemberFn Ada stage_a) ThreeOClock)
          h2    (list 'happens Thaw FourOClock)
          i2    (list 'initiates Thaw (list MemberFn Ada stage_b) FourOClock)
          b1    (list 'instantBefore ThreeOClock FourOClock)
          b2    (list 'instantBefore FourOClock FiveOClock)
          all   [h1 i1 h2 i2 decl b1 b2]
          run   (fn [premises]
                  (let [hs (mapv #(v/assert kb % W) premises)]
                    (try (v/membership-fluent-violations kb MemberFn W)
                         (finally (run! #(v/retract! kb %) hs)))))]
      (declare-member-types! kb [stage_a stage_b] W)
      (v/assert kb (list 'reifiable_function MemberFn) W)
      (v/assert kb (list 'result MemberFn 'fluent) W)
      (doseq [t [ThreeOClock FourOClock FiveOClock]] (v/assert kb (list 'time_point t) W))
      (let [rest-facts [h1 i1 b1 b2]
            orders (concat (map #(concat rest-facts %)
                                (tu/permutations [decl h2 i2]))
                           (map #(tu/shuffled % all) (range 1 13)))]
        (is (= 18 (count orders)) "the six orders of the core premises and the 12 shuffles")
        (testing "6 orders of [decl h2 i2] after [h1 i1 b1 b2], and 12 seeded shuffles of all seven"
          (doseq [order orders]
            (is (= expected (run order)) (str order))))
        (testing "retracting a premise leaves the violations of a KB built without it"
          (doseq [p all]
            (let [without (run (remove #{p} all))
                  hs      (mapv #(v/assert kb % W) all)]
              (try
                (is (= expected (v/membership-fluent-violations kb MemberFn W)) (str p))
                (v/retract! kb (v/handle-of kb p W))
                (is (= without (v/membership-fluent-violations kb MemberFn W))
                    (str "retracting " p))
                (finally (run! #(v/retract! kb %) hs))))))))))

(tu/deftest-kb membership-fluent-clashes-reach-kb-integrity-and-the-violations-ledger
  (tu/with-terms [MemberFn Ada stage_a stage_b Freeze Thaw ThreeOClock FourOClock FiveOClock]
    (let [W  'CxWell
          v1 {:function MemberFn :subject Ada :instant FiveOClock
              :types #{stage_a stage_b} :kind :diachronic}]
      (declare-member-types! kb [stage_a stage_b] W)
      (v/assert kb (list 'diachronicallyDisjoint stage_a stage_b) W)
      (declare-member-fn! kb MemberFn ThreeOClock FourOClock FiveOClock W)
      (v/assert kb (list 'happens Freeze ThreeOClock) W)
      (v/assert kb (list 'initiates Freeze (list MemberFn Ada stage_a) ThreeOClock) W)
      (v/assert kb (list 'happens Thaw FourOClock) W)
      (v/assert kb (list 'initiates Thaw (list MemberFn Ada stage_b) FourOClock) W)
      (v/clear-violations! kb)
      (testing "the audit files each violation once in the violations ledger"
        (is (= #{v1} (v/membership-fluent-violations kb MemberFn W)))
        (v/all-membership-fluent-violations kb W)
        (let [es (filterv #(= :membership-fluent (:violation %)) (v/violations kb))
              d  (:detail (first es))]
          (is (= 1 (count es)))
          (is (= W (:context (first es))))
          (is (= v1 (select-keys d [:function :subject :instant :types :kind])))
          (is (string? (:message d)))
          (is (seq (:message d)))))
      (testing "kb-integrity reports the clash under :membership-fluent and files nothing"
        (v/clear-violations! kb)
        (let [report (v/kb-integrity kb #{} W {:categories #{:membership-fluent}})]
          (is (= :gap (:status report)))
          (is (= [v1] (:membership-fluent report)))
          (is (empty? (filter #(= :membership-fluent (:violation %)) (v/violations kb))))
          (is (contains? (v/kb-integrity kb #{} W) :membership-fluent)
              "and the default sweep runs the pass"))))))

(tu/deftest-kb an-initially-true-membership-fluent-holds-at-every-time-point
  (tu/with-terms [MemberFn Ada stage_a stage_b Thaw ThreeOClock FourOClock FiveOClock]
    (let [W 'CxWell]
      (declare-member-types! kb [stage_a stage_b] W)
      (v/assert kb (list 'diachronicallyDisjoint stage_a stage_b) W)
      (declare-member-fn! kb MemberFn ThreeOClock FourOClock FiveOClock W)
      (v/assert kb (list 'initially (list MemberFn Ada stage_a)) W)
      (v/assert kb (list 'initially (list MemberFn Ada stage_b)) W)
      (testing "both initially-true fluents hold at every time_point"
        (is (= #{{:function MemberFn :subject Ada :instant ThreeOClock
                  :types #{stage_a stage_b} :kind :diachronic}
                 {:function MemberFn :subject Ada :instant FourOClock
                  :types #{stage_a stage_b} :kind :diachronic}
                 {:function MemberFn :subject Ada :instant FiveOClock
                  :types #{stage_a stage_b} :kind :diachronic}}
               (v/membership-fluent-violations kb MemberFn W))))
      (testing "a terminator at four leaves the clash before it and clears the moments after"
        (v/assert kb (list 'happens Thaw FourOClock) W)
        (v/assert kb (list 'terminates Thaw (list MemberFn Ada stage_a) FourOClock) W)
        (is (= #{{:function MemberFn :subject Ada :instant ThreeOClock
                  :types #{stage_a stage_b} :kind :diachronic}
                 {:function MemberFn :subject Ada :instant FourOClock
                  :types #{stage_a stage_b} :kind :diachronic}}
               (v/membership-fluent-violations kb MemberFn W)))))))

(tu/deftest-kb a-timeless-disjoint-pair-is-a-membership-fluent-clash
  (tu/with-terms [MemberFn Ada stage_a stage_b Freeze Thaw ThreeOClock FourOClock FiveOClock]
    (let [W 'CxWell]
      (declare-member-types! kb [stage_a stage_b] W)
      (v/assert kb (list 'disjoint stage_a stage_b) W)
      (declare-member-fn! kb MemberFn ThreeOClock FourOClock FiveOClock W)
      (v/assert kb (list 'happens Freeze ThreeOClock) W)
      (v/assert kb (list 'initiates Freeze (list MemberFn Ada stage_a) ThreeOClock) W)
      (v/assert kb (list 'happens Thaw FourOClock) W)
      (v/assert kb (list 'initiates Thaw (list MemberFn Ada stage_b) FourOClock) W)
      (is (= #{{:function MemberFn :subject Ada :instant FiveOClock
                :types #{stage_a stage_b} :kind :disjoint}}
             (v/membership-fluent-violations kb MemberFn W))))))

(tu/deftest-kb a-membership-fluent-clash-is-not-refused-at-assert
  (tu/with-terms [MemberFn Ada stage_a stage_b Freeze Thaw ThreeOClock FourOClock FiveOClock]
    (let [W 'CxWell]
      (declare-member-types! kb [stage_a stage_b] W)
      (v/assert kb (list 'diachronicallyDisjoint stage_a stage_b) W)
      (declare-member-fn! kb MemberFn ThreeOClock FourOClock FiveOClock W)
      (v/assert kb (list 'happens Freeze ThreeOClock) W)
      (v/assert kb (list 'initiates Freeze (list MemberFn Ada stage_a) ThreeOClock) W)
      (v/assert kb (list 'happens Thaw FourOClock) W)
      (let [h (v/try-assert kb (list 'initiates Thaw (list MemberFn Ada stage_b) FourOClock) W)]
        (is (integer? h))
        (is (v/believed? kb h))
        (is (seq (v/membership-fluent-violations kb MemberFn W)))))))

(tu/deftest-kb a-rigid-but-non-eternal-fact-in-one-year-slice-is-unknown-in-an-unrelated-year
  ;; The contrast: person carries (time_invariant_relation person) in organism.txt but no
  ;; eternal_predicate mark — core.txt says a rigid type need not be eternal. 1800 is a
  ;; sibling of 2040 with no genlCx path, so the fact is unknown there, not false.
  (declare-cxtimefn! kb)
  (tu/with-terms [Ann Bob]
    (let [y2040 (slice '(DatetimeFn "2040"))
          y1800 (slice '(DatetimeFn "1800"))]
      (v/assert kb (list 'birthYearOf Ann 2000) 'CxUniverse)
      (v/assert kb (list 'birthYearOf Bob 2030) 'CxUniverse)
      (v/assert kb (list 'person Bob) y2040)
      (testing "a rigid but non-eternal fact is unknown, not false, from the unrelated 1800 slice"
        (is (not (v/ask? kb (list 'person Bob) y1800)))
        (is (= :unknown (verdict kb (list 'person Bob) y1800)))
        (is (not (v/ask? kb (list 'not (list 'person Bob)) y1800)))))))

(tu/deftest-kb a-rigid-non-eternal-type-disjoint-from-sempiternal-is-existence-bounded
  (testing "person is time-invariant, not eternal, and separated from sempiternal"
    (is (true? (v/ask? kb '(time_invariant_relation person) U)))
    (is (not (v/ask? kb '(eternal_predicate person) U)))
    (is (true? (v/disjoint? kb 'person 'sempiternal))))
  (testing "its members bound a tuple at position 1, and human inherits the classification"
    (is (= #{1} (checks/existence-bounded-positions kb 'person U)))
    (is (= #{1} (checks/existence-bounded-positions kb 'human U))))
  (testing "a time-varying relation's bound is the state's extent, not an argument's existence"
    (is (true? (v/ask? kb '(time_varying_relation alive) U)))
    (is (= #{} (checks/existence-bounded-positions kb 'alive U)))
    (is (= #{} (checks/existence-bounded-positions kb 'marriedTo U)))))

(tu/deftest-kb a-binary-relation-states-the-positions-whose-argument-bounds-its-tuples
  (tu/with-terms [birthPlaceOf adjacentTo]
    (v/assert kb (list 'binary_predicate birthPlaceOf) U M)
    (v/assert kb (list 'existenceBoundedInArg birthPlaceOf 1) U M)
    (v/assert kb (list 'symmetric adjacentTo) U M)
    (v/assert kb (list 'existenceBoundedInArg adjacentTo 1) U M)
    (v/assert kb (list 'existenceBoundedInArg adjacentTo 2) U M)
    (testing "a binary relation bounds its tuples at the one position it declares"
      (is (= #{1} (checks/existence-bounded-positions kb birthPlaceOf U))))
    (testing "a symmetric relation declares both positions, since either argument bounds the tuple"
      (is (= #{1 2} (checks/existence-bounded-positions kb adjacentTo U))))))

(tu/deftest-kb a-start-and-end-date-state-a-things-existence-and-a-birth-answers-a-start
  (tu/with-terms [Ann LifeOfAnn]
    (v/assert kb (list 'human Ann) U M)
    (v/assert kb (list 'birthDate Ann '(MonthFn 1902 1)) U M)
    (v/assert kb (list 'endDate Ann '(DayFn 1980 5 1)) U M)
    (v/assert kb (list 'time_interval LifeOfAnn) U M)
    (v/assert kb (list 'timeOf Ann LifeOfAnn) U M)
    (testing "a birth answers a startDate goal through the genl edge"
      (is (true? (v/ask? kb (list 'startDate Ann '(MonthFn 1902 1)) U))))
    (testing "the end date and the qualitative time are believed"
      (is (true? (v/ask? kb (list 'endDate Ann '(DayFn 1980 5 1)) U)))
      (is (true? (v/ask? kb (list 'timeOf Ann LifeOfAnn) U))))))

(tu/deftest-kb the-existence-bound-is-the-same-in-every-arrival-order
  (doseq [order (tu/permutations [:unary :invariant :separation])]
    (tu/with-terms [p]
      (doseq [k order]
        (v/assert kb (case k
                       :unary      (list 'unary_predicate p)
                       :invariant  (list 'time_invariant_relation p)
                       :separation (list 'disjoint p 'sempiternal))
                  U M))
      (is (= #{1} (checks/existence-bounded-positions kb p U)))))
  (tu/with-terms [q]
    (v/assert kb (list 'time_invariant_relation q) U M)
    (v/assert kb (list 'disjoint q 'sempiternal) U M)
    (is (= #{} (checks/existence-bounded-positions kb q U))))
  (tu/with-terms [r]
    (v/assert kb (list 'unary_predicate r) U M)
    (v/assert kb (list 'disjoint r 'sempiternal) U M)
    (is (= #{} (checks/existence-bounded-positions kb r U))))
  (tu/with-terms [s]
    (v/assert kb (list 'unary_predicate s) U M)
    (v/assert kb (list 'time_invariant_relation s) U M)
    (is (= #{} (checks/existence-bounded-positions kb s U))))
  (tu/with-terms [t]
    (v/assert kb (list 'unary_predicate t) U M)
    (v/assert kb (list 'time_invariant_relation t) U M)
    (v/assert kb (list 'disjoint t 'sempiternal) U M)
    (v/assert kb (list 'eternal_predicate t) U M)
    (is (= #{} (checks/existence-bounded-positions kb t U))))
  (tu/with-terms [w]
    (v/assert kb (list 'unary_predicate w) U M)
    (v/assert kb (list 'time_invariant_relation w) U M)
    (v/assert kb (list 'disjoint w 'sempiternal) U M)
    (is (= #{1} (checks/existence-bounded-positions kb w U)))
    (v/retract! kb (v/handle-of kb (list 'disjoint w 'sempiternal) U))
    (is (= #{} (checks/existence-bounded-positions kb w U)))))

(defn- result-membership-verdicts
  "The verdicts of `(type k)` read in the 1890 and 1903 slices of CxUniverse, the monad
  the value's declaration holds in."
  [kb type k]
  {:1890 (verdict kb (list type k) (slice 'CxUniverse '(DatetimeFn "1890")))
   :1903 (verdict kb (list type k) (slice 'CxUniverse '(DatetimeFn "1903")))})

(tu/deftest-kb a-time-invariant-result-type-is-unknown-before-its-value-exists
  (declare-cxtimefn! kb)
  (tu/with-terms [Albert FirstbornChildFn]
    (v/assert kb (list 'reifiable_function FirstbornChildFn) U M)
    (let [E        (list FirstbornChildFn Albert)
          k        (nat/constant-for nat-read/nat-namespace E)
          all      [:decl :bound :app]
          premise  {:decl  #(v/assert kb (list 'result FirstbornChildFn 'human) U M)
                    :bound #(v/assert kb (list 'startDate E '(MonthFn 1902 1)) U M)
                    :app   #(v/assert kb (list 'person E) U M)}
          asserted (atom [])
          clear!   (fn []
                     (doseq [h (reverse @asserted)] (try (v/retract! kb h) (catch Throwable _)))
                     (reset! asserted [])
                     (when-let [h (v/handle-of kb (list 'natFormula k E) U)]
                       (try (v/retract! kb h) (catch Throwable _))))
          order!   (fn [ks]
                     (clear!)
                     (reset! asserted (mapv (fn [kk] ((premise kk))) ks))
                     @asserted)
          read     (fn [] (result-membership-verdicts kb 'human k))]
      (testing "every arrival order of the declaration, the bound and the application agrees"
        (is (= #{{:1890 :unknown :1903 :true}}
               (into #{}
                     (for [order (tu/permutations all)]
                       (let [a (do (order! order) (read))] (clear!) a))))))
      (testing "retracting a premise leaves the answers the KB that never stated it gives"
        (doseq [kk all]
          (let [others    (vec (remove #{kk} all))
                without   (do (order! others) (let [a (read)] (clear!) a))
                retracted (let [hs (order! all)
                                h  (nth hs (.indexOf all kk))
                                a  (do (v/retract! kb h) (read))]
                            (clear!) a)]
            (is (= without retracted) (str kk " retracted"))))))))

(tu/deftest-kb a-result-declaration-stated-in-a-slice-types-its-value-only-there
  (declare-cxtimefn! kb)
  (tu/with-terms [Albert FirstbornChildFn]
    (v/assert kb (list 'reifiable_function FirstbornChildFn) U M)
    (let [E       (list FirstbornChildFn Albert)
          k       (nat/constant-for nat-read/nat-namespace E)
          y2000   (slice '(DatetimeFn "2000"))
          jun2000 (slice '(DatetimeFn "2000-06"))
          y2001   (slice '(DatetimeFn "2001"))]
      (v/assert kb (list 'result FirstbornChildFn 'human) y2000 M)
      (v/assert kb (list 'person E) y2000 M)
      (testing "the declaring slice and its descendant month see the membership"
        (is (true? (v/ask? kb (list 'human k) y2000)))
        (is (true? (v/ask? kb (list 'human k) jun2000))))
      (testing "a sibling year and CxUniverse do not"
        (is (not (v/ask? kb (list 'human k) y2001)))
        (is (= :unknown (verdict kb (list 'human k) y2001)))
        (is (not (v/ask? kb (list 'human k) U)))))))

(tu/deftest-kb a-result-membership-follows-a-changed-context-time
  (tu/with-terms [Albert FirstbornChildFn]
    (v/assert kb (list 'reifiable_function FirstbornChildFn) U M)
    (let [E       (list FirstbornChildFn Albert)
          k       (nat/constant-for nat-read/nat-namespace E)
          y2000   (slice 'CxStory '(DatetimeFn "2000-06"))
          y2001   (slice 'CxStory '(DatetimeFn "2001-06"))]
      (v/assert kb (list 'result FirstbornChildFn 'human) 'CxStory M)
      (v/assert kb (list 'cxTimeOf 'CxStory '(YearFn 2000)) U M)
      (v/assert kb (list 'person E) 'CxStory M)
      (testing "the membership holds in the year the declaration's context states"
        (is (true? (v/ask? kb (list 'human k) y2000)))
        (is (not (v/ask? kb (list 'human k) y2001))))
      (v/retract! kb (v/handle-of kb (list 'cxTimeOf 'CxStory '(YearFn 2000)) U))
      (v/assert kb (list 'cxTimeOf 'CxStory '(YearFn 2001)) U M)
      (testing "and moves when the context's time changes"
        (is (not (v/ask? kb (list 'human k) y2000)))
        (is (true? (v/ask? kb (list 'human k) y2001)))))))

(tu/deftest-kb a-fact-in-a-context-with-a-stated-forever-time-is-out
  (doseq [order [:time-first :fact-first]]
    (tu/with-terms [Ann CxStory]
      (v/assert kb (list 'context CxStory) U)
      (let [time-fact #(v/assert kb (list 'cxTimeOf CxStory 'Forever) U M)
            fact      #(v/assert kb (list 'human Ann) CxStory)]
        (if (= order :time-first) (do (time-fact) (fact)) (do (fact) (time-fact)))
        (testing (str order)
          (is (not (v/ask? kb (list 'human Ann) CxStory)))
          (is (= :unknown (verdict kb (list 'human Ann) CxStory)))
          (is (not (v/ask? kb (list 'not (list 'human Ann)) CxStory))))))))

(tu/deftest-kb a-monotonic-fact-in-a-context-with-a-stated-forever-time-stands
  (doseq [order [:time-first :fact-first]]
    (tu/with-terms [Ann CxStory]
      (v/assert kb (list 'context CxStory) U)
      (let [time-fact #(v/assert kb (list 'cxTimeOf CxStory 'Forever) U M)
            fact      #(v/assert kb (list 'human Ann) CxStory M)]
        (if (= order :time-first) (do (time-fact) (fact)) (do (fact) (time-fact)))
        (let [h (v/handle-of kb (list 'human Ann) CxStory)]
          (testing (str order)
            (is (= :true (verdict kb (list 'human Ann) CxStory)))
            (is (not-any? #(contains? (:nogood %) h) (concat (v/conflicts kb) (v/contradictions kb))))))))))

(tu/deftest-kb a-bounded-context-time-overlapping-the-values-existence-leaves-the-fact-in
  (doseq [order [:time-first :fact-first :bounds-first]]
    (tu/with-terms [Ann CxStory]
      (v/assert kb (list 'context CxStory) U)
      (let [time-fact #(v/assert kb (list 'cxTimeOf CxStory '(YearFn 1950)) U M)
            fact      #(v/assert kb (list 'human Ann) CxStory)
            bounds    #(do (v/assert kb (list 'startDate Ann '(MonthFn 1902 1)) U M)
                           (v/assert kb (list 'endDate Ann '(DayFn 1980 5 1)) U M))]
        (case order
          :time-first   (do (bounds) (time-fact) (fact))
          :fact-first   (do (bounds) (fact) (time-fact))
          :bounds-first (do (fact) (time-fact) (bounds)))
        (testing (str order)
          (is (true? (v/ask? kb (list 'human Ann) CxStory)))
          (is (= :true (verdict kb (list 'human Ann) CxStory))))))))

(tu/deftest-kb a-bounded-context-time-missing-the-values-existence-makes-the-fact-out
  (doseq [order [:time-first :fact-first :bounds-first]]
    (tu/with-terms [Ann CxStory]
      (v/assert kb (list 'context CxStory) U)
      (let [time-fact #(v/assert kb (list 'cxTimeOf CxStory '(YearFn 2000)) U M)
            fact      #(v/assert kb (list 'human Ann) CxStory)
            bounds    #(do (v/assert kb (list 'startDate Ann '(MonthFn 1902 1)) U M)
                           (v/assert kb (list 'endDate Ann '(DayFn 1980 5 1)) U M))]
        (case order
          :time-first   (do (bounds) (time-fact) (fact))
          :fact-first   (do (bounds) (fact) (time-fact))
          :bounds-first (do (fact) (time-fact) (bounds)))
        (testing (str order)
          (is (not (v/ask? kb (list 'human Ann) CxStory)))
          (is (= :unknown (verdict kb (list 'human Ann) CxStory))))))))

(tu/deftest-kb a-context-time-that-extends-beyond-the-values-existence-makes-the-fact-out
  (doseq [order [:time-first :fact-first :bounds-first]]
    (tu/with-terms [Ann CxStory]
      (v/assert kb (list 'context CxStory) U)
      (let [time-fact #(v/assert kb (list 'cxTimeOf CxStory
                                          '(IntervalAfterFn (StartFn (YearFn 1700)))) U M)
            fact      #(v/assert kb (list 'human Ann) CxStory)
            bounds    #(v/assert kb (list 'startDate Ann '(YearFn 1990)) U M)]
        (case order
          :time-first   (do (bounds) (time-fact) (fact))
          :fact-first   (do (bounds) (fact) (time-fact))
          :bounds-first (do (fact) (time-fact) (bounds)))
        (testing (str order)
          (is (not (v/ask? kb (list 'human Ann) CxStory)))
          (is (= :unknown (verdict kb (list 'human Ann) CxStory))))))))

(tu/deftest-kb retracting-the-context-time-returns-the-fact-to-the-belief-a-kb-without-it-gives
  (doseq [order [:time-first :fact-first]]
    (tu/with-terms [Ann CxStory]
      (v/assert kb (list 'context CxStory) U)
      (v/assert kb (list 'startDate Ann '(MonthFn 1902 1)) U M)
      (v/assert kb (list 'endDate Ann '(DayFn 1980 5 1)) U M)
      (let [time-fact #(v/assert kb (list 'cxTimeOf CxStory 'Forever) U M)
            fact      #(v/assert kb (list 'human Ann) CxStory)]
        (if (= order :time-first) (do (time-fact) (fact)) (do (fact) (time-fact)))
        (is (not (v/ask? kb (list 'human Ann) CxStory)))
        (v/retract! kb (v/handle-of kb (list 'cxTimeOf CxStory 'Forever) U))
        (testing (str order " after the time is retracted")
          (is (true? (v/ask? kb (list 'human Ann) CxStory)))
          (is (= :true (verdict kb (list 'human Ann) CxStory))))))))

(tu/deftest-kb a-firing-that-used-a-defeated-fact-is-withdrawn
  (tu/with-terms [Ann CxStory mortal]
    (v/assert kb (list 'context CxStory) U)
    (v/assert kb (list 'set/forwardRule (list 'implies (list 'human '?x) (list mortal '?x))) U M)
    (v/assert kb (list 'human Ann) CxStory)
    (testing "the fact holds and the rule fires while no time is stated"
      (is (true? (v/ask? kb (list 'human Ann) CxStory)))
      (is (true? (v/ask? kb (list mortal Ann) CxStory))))
    (v/assert kb (list 'cxTimeOf CxStory 'Forever) U M)
    (testing "the defeat withdraws the fact and the conclusion the firing drew from it"
      (is (not (v/ask? kb (list 'human Ann) CxStory)))
      (is (not (v/ask? kb (list mortal Ann) CxStory)))
      (is (= :unknown (verdict kb (list mortal Ann) CxStory))))))

(def ^:private gap-moment
  "A moment in the gap `two-piece-existence!` leaves: after the first piece's end and
  before the second's start."
  '(InstantFn 2000 1 2 12 0 0))

(defn- two-piece-existence!
  "State the intermittent time `exists` with two separated pieces, `p1` and `p2`, and
  answer the handles.  Each piece is a `time_interval` bounded by calendar moments, and the
  gap between them is the half-open day from `p1`'s end to `p2`'s start."
  [kb p1 p2 exists]
  (mapv #(v/assert kb % U M)
        [(list 'time_interval p1) (list 'time_interval p2)
         (list 'intermittent_time exists)
         (list 'partOf p1 exists) (list 'partOf p2 exists)
         (list 'startOf p1 '(InstantFn 2000 1 1 0 0 0))
         (list 'endOf p1 '(InstantFn 2000 1 2 0 0 0))
         (list 'startOf p2 '(InstantFn 2000 1 3 0 0 0))
         (list 'endOf p2 '(InstantFn 2000 1 4 0 0 0))]))

(tu/deftest-kb an-intermittent-context-time-places-one-membership-per-unbroken-piece
  (declare-cxtimefn! kb)
  (tu/with-terms [Albert FirstbornChildFn CxStory P1 P2 Exists]
    (v/assert kb (list 'reifiable_function FirstbornChildFn) U M)
    (two-piece-existence! kb P1 P2 Exists)
    (v/assert kb (list 'cxTimeOf CxStory Exists) U M)
    (v/assert kb (list 'result FirstbornChildFn 'human) CxStory M)
    (let [E    (list FirstbornChildFn Albert)
          k    (nat/constant-for nat-read/nat-namespace E)
          read (fn [] {:p1 (verdict kb (list 'human k) (slice CxStory P1))
                       :p2 (verdict kb (list 'human k) (slice CxStory P2))
                       :gap (verdict kb (list 'human k) (slice CxStory gap-moment))})]
      (v/assert kb (list 'person E) CxStory M)
      (testing "the membership is placed in each piece and not in the gap"
        (is (= {:p1 :true :p2 :true :gap :unknown} (read))))
      (testing "one membership is stored per piece"
        (is (= 2 (count (distinct (map :context
                                       (v/sentexes-matching kb (list 'human k) '?ctx)))))))
      (testing "a bounded existence keeps each piece's membership and the gap unknown"
        (v/assert kb (list 'startDate E '(MonthFn 2000 1)) U M)
        (v/assert kb (list 'endDate E '(MonthFn 2000 12)) U M)
        (is (= {:p1 :true :p2 :true :gap :unknown} (read)))))))

(tu/deftest-kb an-intermittent-existence-bounds-the-read-in-each-unbroken-piece
  (declare-cxtimefn! kb)
  (tu/with-terms [Albert FirstbornChildFn P1 P2 Exists]
    (v/assert kb (list 'reifiable_function FirstbornChildFn) U M)
    (let [E      (list FirstbornChildFn Albert)
          k      (nat/constant-for nat-read/nat-namespace E)
          read   (fn [] {:p1 (verdict kb (list 'human k) (slice U P1))
                         :p2 (verdict kb (list 'human k) (slice U P2))
                         :gap (verdict kb (list 'human k) (slice U gap-moment))})
          exists #(v/assert kb (list 'timeOf E Exists) U M)]
      (testing "the application arriving before the existence still reads true in each piece and unknown in the gap"
        (v/assert kb (list 'person E) U M)
        (v/assert kb (list 'result FirstbornChildFn 'human) U M)
        (two-piece-existence! kb P1 P2 Exists)
        (exists)
        (is (= {:p1 :true :p2 :true :gap :unknown} (read)))
        (is (= 1 (count (distinct (map :context
                                       (v/sentexes-matching kb (list 'human k) '?ctx)))))))
      (testing "retracting the timeOf leaves the monad placement the KB without it gives"
        (v/retract! kb (v/handle-of kb (list 'timeOf E Exists) U))
        (is (= {:p1 :true :p2 :true :gap :true} (read))))
      (testing "retracting a piece's partOf bounds the read to the piece that remains"
        (exists)
        (v/retract! kb (v/handle-of kb (list 'partOf P2 Exists) U))
        (is (= {:p1 :true :p2 :unknown :gap :unknown} (read)))))))

(tu/deftest-kb ^:slow an-intermittent-existence-bounds-every-arrival-order-the-same
  (declare-cxtimefn! kb)
  (tu/with-terms [Albert FirstbornChildFn P1 P2 Exists]
    (v/assert kb (list 'reifiable_function FirstbornChildFn) U M)
    (let [E        (list FirstbornChildFn Albert)
          k        (nat/constant-for nat-read/nat-namespace E)
          all      [:decl :app :timeOf :pieces]
          premise  {:decl   #(v/assert kb (list 'result FirstbornChildFn 'human) U M)
                    :app    #(v/assert kb (list 'person E) U M)
                    :timeOf #(v/assert kb (list 'timeOf E Exists) U M)
                    :pieces #(two-piece-existence! kb P1 P2 Exists)}
          asserted (atom [])
          clear!   (fn []
                     (doseq [h (reverse (flatten @asserted))]
                       (when (integer? h) (try (v/retract! kb h) (catch Throwable _))))
                     (reset! asserted [])
                     (when-let [h (v/handle-of kb (list 'natFormula k E) U)]
                       (try (v/retract! kb h) (catch Throwable _))))
          order!   (fn [ks]
                     (clear!)
                     (reset! asserted (mapv (fn [kk] ((premise kk))) ks))
                     @asserted)
          read     (fn [] {:p1 (verdict kb (list 'human k) (slice U P1))
                           :p2 (verdict kb (list 'human k) (slice U P2))
                           :gap (verdict kb (list 'human k) (slice U gap-moment))})]
      (testing "every arrival order of the declaration, the application, the time and the pieces agrees"
        (is (= #{{:p1 :true :p2 :true :gap :unknown}}
               (into #{}
                     (for [order (tu/permutations all)]
                       (let [a (do (order! order) (read))] (clear!) a))))))
      (testing "retracting a premise leaves the answers the KB that never stated it gives"
        (doseq [kk all]
          (let [others    (vec (remove #{kk} all))
                without   (do (order! others) (let [a (read)] (clear!) a))
                retracted (let [hs (order! all)
                                _  (doseq [h (flatten [(nth hs (.indexOf all kk))])]
                                     (when (integer? h) (v/retract! kb h)))
                                a  (read)]
                            (clear!) a)]
            (is (= without retracted) (str kk " retracted"))))))))

(defn- every-order-and-retraction
  "Assert the thunks of `premises`, each answering the handle or handles it stored, in
  every arrival order, and retract each premise in turn from the KB holding all of them.
  Answers `{:orders #{read …} :retracted {key [never retracted]}}`: the distinct `(read)`
  answers over the orders, and per premise the answer of the KB that never stated it
  beside the answer after its retraction.  Each run starts from a KB holding none of them
  and no map of `k`'s expression `E`; a nil `k` clears no map."
  [kb premises k E read]
  (let [ks       (vec (keys premises))
        asserted (atom [])
        clear!   (fn []
                   (doseq [h (reverse (flatten @asserted))]
                     (when (integer? h) (try (v/retract! kb h) (catch Throwable _))))
                   (reset! asserted [])
                   (when-let [h (and k (v/handle-of kb (list 'natFormula k E) U))]
                     (try (v/retract! kb h) (catch Throwable _))))
        state!   (fn [order] (clear!) (reset! asserted (mapv #((premises %)) order)))
        answer   (fn [order] (state! order) (let [a (read)] (clear!) a))]
    {:orders    (into #{} (map answer) (tu/permutations ks))
     :retracted (into {} (for [kk ks]
                           [kk [(answer (filterv #(not= kk %) ks))
                                (let [hs (state! ks)]
                                  (doseq [h (flatten [(nth hs (.indexOf ^java.util.List ks kk))])]
                                    (when (integer? h) (v/retract! kb h)))
                                  (let [a (read)] (clear!) a))]]))}))

(defn- stored-contexts
  "The contexts holding a believed `(type k)`."
  [kb type k]
  (set (map :context (v/sentexes-matching kb (list type k) '?ctx))))

(tu/deftest-kb a-result-type-of-a-non-reifiable-application-reads-the-values-existence
  (declare-cxtimefn! kb)
  (tu/with-terms [Albert FirstbornChildFn]
    (let [E    (list FirstbornChildFn Albert)
          read (fn [] {:monad    {:1890 (verdict kb (list 'human E) (slice '(DatetimeFn "1890")))
                                  :1903 (verdict kb (list 'human E) (slice '(DatetimeFn "1903")))}
                       :universe {:1890 (verdict kb (list 'human E) (slice U '(DatetimeFn "1890")))
                                  :1903 (verdict kb (list 'human E) (slice U '(DatetimeFn "1903")))}})
          {:keys [orders retracted]}
          (every-order-and-retraction
           kb {:decl  #(do (v/assert kb (list 'unary_function FirstbornChildFn) U M)
                           (v/assert kb (list 'arg FirstbornChildFn 1 'human) U M)
                           (v/assert kb (list 'result FirstbornChildFn 'human) U M))
               :bound #(v/assert kb (list 'birthDate E '(MonthFn 1902 1)) U M)
               :app   #(v/assert kb (list 'person E) U M)}
           nil E read)]
      (testing "the written application reads unknown before the bound and true after in both monads"
        (is (= #{{:monad    {:1890 :unknown :1903 :true}
                  :universe {:1890 :unknown :1903 :true}}}
               orders)))
      (testing "retracting a premise leaves the answers the KB that never stated it gives"
        (doseq [[kk [never after]] retracted]
          (is (= never after) (str kk " retracted")))))))

(tu/deftest-kb the-issue-minimal-case-reads-unknown-before-the-birth-and-true-after
  (declare-cxtimefn! kb)
  (tu/with-terms [Albert FirstbornChildFn]
    (v/assert kb (list 'unary_function FirstbornChildFn) U)
    (v/assert kb (list 'arg FirstbornChildFn 1 'human) U)
    (v/assert kb (list 'result FirstbornChildFn 'human) U)
    (let [E (list FirstbornChildFn Albert)]
      (v/assert kb (list 'birthDate E '(MonthFn 1902 1)) U)
      (testing "the issue's minimal case reads unknown before the birth and true after"
        (is (= :unknown (verdict kb (list 'human E) (slice '(DatetimeFn "1890")))))
        (is (= :true (verdict kb (list 'human E) (slice '(DatetimeFn "1903")))))))))

(tu/deftest-kb a-bound-in-a-deployment-context-filters-the-result-type-prover-for-a-reader-that-sees-it
  (declare-cxtimefn! kb)
  (tu/with-terms [Albert FirstbornChildFn CxTra CxDesk CxForge q]
    (doseq [c [CxTra CxDesk CxForge]] (v/assert kb (list 'context c) U))
    (v/assert kb (list 'genlCx CxDesk CxTra) U M)
    (v/assert kb (list 'genlCx CxForge CxTra) U M)
    (v/assert kb (list 'unary_function FirstbornChildFn) U M)
    (v/assert kb (list 'arg FirstbornChildFn 1 'human) U M)
    (v/assert kb (list 'result FirstbornChildFn 'human) CxTra M)
    (let [E (list FirstbornChildFn Albert)]
      (v/assert kb (list 'startDate E '(MonthFn 2024 1)) CxDesk M)
      (testing "a reader that sees the deployment bound hides the type before the start and keeps it after"
        (is (= :unknown (verdict kb (list 'human E) (slice CxDesk '(MonthFn 2023 6)))))
        (is (= :true (verdict kb (list 'human E) (slice CxDesk '(MonthFn 2024 6))))))
      (testing "a sibling reader that does not see the bound keeps the type before the start"
        (is (= :true (verdict kb (list 'human E) (slice CxForge '(MonthFn 2023 6))))))
      (testing "a result type declared eternal is not bounded by existence"
        (v/assert kb (list 'unary_predicate q) U M)
        (v/assert kb (list 'time_invariant_relation q) U M)
        (v/assert kb (list 'disjoint q 'sempiternal) U M)
        (v/assert kb (list 'eternal_predicate q) U M)
        (v/assert kb (list 'result FirstbornChildFn q) CxTra M)
        (is (= :true (verdict kb (list q E) (slice CxDesk '(MonthFn 2023 6))))))
      (testing "a result on a non-reifiable function with no bound answers its type"
        (is (= :true (verdict kb (list 'time_interval (list 'DatetimeFn "2020"))
                              (slice CxDesk '(MonthFn 2023 6)))))))))

(tu/deftest-kb a-result-membership-is-placed-the-same-whichever-context-writes-the-application-first
  (tu/with-terms [Albert FirstbornChildFn CxA CxB]
    (v/assert kb (list 'reifiable_function FirstbornChildFn) U M)
    (let [E (list FirstbornChildFn Albert)
          k (nat/constant-for nat-read/nat-namespace E)
          {:keys [orders retracted]}
          (every-order-and-retraction
           kb {:decl  #(v/assert kb (list 'result FirstbornChildFn 'human) CxA M)
               :use-a #(v/assert kb (list 'person E) CxA M)
               :use-b #(v/assert kb (list 'person E) CxB M)}
           k E #(hash-map :a (verdict kb (list 'human k) CxA)
                          :b (verdict kb (list 'human k) CxB)
                          :stored (stored-contexts kb 'human k)))]
      (testing "every arrival order places the membership in the declaring context alone"
        (is (= #{{:a :true :b :unknown :stored #{CxA}}} orders)))
      (testing "retracting a premise leaves the answers the KB that never stated it gives"
        (doseq [[kk [never after]] retracted] (is (= never after) (str kk " retracted")))))))

(tu/deftest-kb each-declaring-context-places-its-own-result-membership
  (declare-cxtimefn! kb)
  (tu/with-terms [Albert FirstbornChildFn CxStory]
    (v/assert kb (list 'reifiable_function FirstbornChildFn) U M)
    (v/assert kb (list 'cxTimeOf CxStory '(YearFn 2000)) U M)
    (let [E (list FirstbornChildFn Albert)
          k (nat/constant-for nat-read/nat-namespace E)
          {:keys [orders retracted]}
          (every-order-and-retraction
           kb {:universe #(v/assert kb (list 'result FirstbornChildFn 'human) U M)
               :story    #(v/assert kb (list 'result FirstbornChildFn 'human) CxStory M)
               :app      #(v/assert kb (list 'person E) CxStory M)}
           k E #(hash-map :1990 (verdict kb (list 'human k) (slice U '(DatetimeFn "1990")))
                          :story (verdict kb (list 'human k) (slice CxStory '(DatetimeFn "2000-06")))
                          :stored (count (stored-contexts kb 'human k))))]
      (testing "CxUniverse's declaration holds in every year and CxStory's in its own"
        (is (= #{{:1990 :true :story :true :stored 2}} orders)))
      (testing "retracting a declaration leaves the other's placement"
        (is (= {:1990 :unknown :story :true :stored 1} (second (:universe retracted))))
        (is (= {:1990 :true :story :true :stored 1} (second (:story retracted)))))
      (testing "retracting a premise leaves the answers the KB that never stated it gives"
        (doseq [[kk [never after]] retracted] (is (= never after) (str kk " retracted")))))))

(tu/deftest-kb a-mention-in-a-slice-places-the-membership-in-each-piece-of-the-context-time
  (declare-cxtimefn! kb)
  (tu/with-terms [Albert FirstbornChildFn CxStory P1 P2 P3 ExistsA ExistsB]
    (v/assert kb (list 'reifiable_function FirstbornChildFn) U M)
    (v/assert kb (list 'context CxStory) U M)
    (two-piece-existence! kb P1 P2 ExistsA)
    (stated! kb (list 'time_interval P3)
             (list 'intermittent_time ExistsB)
             (list 'partOf P1 ExistsB)
             (list 'partOf P3 ExistsB)
             (list 'startOf P3 '(InstantFn 2000 2 1 0 0 0))
             (list 'endOf P3 '(InstantFn 2000 2 2 0 0 0)))
    (v/assert kb (list 'cxTimeOf CxStory ExistsA) U M)
    (v/assert kb (list 'result FirstbornChildFn 'human) CxStory M)
    (let [E        (list FirstbornChildFn Albert)
          k        (nat/constant-for nat-read/nat-namespace E)
          asserted (atom [])
          a!       (fn [s c] (swap! asserted conj (v/assert kb s c M)))
          clear!   (fn []
                     (doseq [h (reverse @asserted)] (try (v/retract! kb h) (catch Throwable _)))
                     (reset! asserted [])
                     (when-let [h (v/handle-of kb (list 'natFormula k E) U)]
                       (try (v/retract! kb h) (catch Throwable _))))
          read     (fn [] {:p1     (verdict kb (list 'human k) (slice CxStory P1))
                           :p2     (verdict kb (list 'human k) (slice CxStory P2))
                           :p3     (verdict kb (list 'human k) (slice CxStory P3))
                           :stored (set (map :context
                                             (v/sentexes-matching kb (list 'human k) '?ctx)))})]
      (testing "both orders place one membership per piece of the context's intermittent time"
        (let [time-first (do (a! (list 'timeOf E ExistsB) U)
                             (a! (list 'person E) CxStory)
                             (let [r (read)] (clear!) r))
              fact-first (do (a! (list 'person E) CxStory)
                             (a! (list 'timeOf E ExistsB) U)
                             (let [r (read)] (clear!) r))]
          (is (= {:p1 :true :p2 :unknown :p3 :unknown} (dissoc time-first :stored)))
          (is (= 2 (count (:stored time-first))))
          (is (= time-first fact-first))))
      (testing "retracting the declaration removes the membership"
        (a! (list 'timeOf E ExistsB) U)
        (a! (list 'person E) CxStory)
        (v/retract! kb (v/handle-of kb (list 'result FirstbornChildFn 'human) CxStory))
        (is (= :unknown (:p1 (read))))
        (clear!)
        (v/assert kb (list 'result FirstbornChildFn 'human) CxStory M))
      (testing "retracting the mention leaves the membership the timeOf still holds"
        (a! (list 'timeOf E ExistsB) U)
        (a! (list 'person E) CxStory)
        (v/retract! kb (v/handle-of kb (list 'person E) CxStory))
        (is (= :true (:p1 (read))))
        (clear!)))))

(tu/deftest-kb a-value-existing-outside-the-context-time-reads-unknown-there
  (declare-cxtimefn! kb)
  (tu/with-terms [Albert FirstbornChildFn CxStory]
    (v/assert kb (list 'reifiable_function FirstbornChildFn) U M)
    (v/assert kb (list 'cxTimeOf CxStory '(YearFn 2000)) U M)
    (let [E (list FirstbornChildFn Albert)
          k (nat/constant-for nat-read/nat-namespace E)
          {:keys [orders retracted]}
          (every-order-and-retraction
           kb {:decl #(v/assert kb (list 'result FirstbornChildFn 'human) CxStory M)
               :app  #(v/assert kb (list 'person E) CxStory M)
               :time #(v/assert kb (list 'timeOf E '(YearFn 2001)) U M)}
           k E #(hash-map :2000 (verdict kb (list 'human k) (slice CxStory '(DatetimeFn "2000-06")))
                          :2001 (verdict kb (list 'human k) (slice CxStory '(DatetimeFn "2001-06")))
                          :stored (count (stored-contexts kb 'human k))))]
      (testing "the time is stored in every order, the membership stays in the context's time slice, and the read answers unknown where the value's existence misses"
        (is (= #{{:2000 :unknown :2001 :unknown :stored 1}} orders)))
      (testing "retracting the time places the membership the KB without it holds"
        (is (= {:2000 :true :2001 :unknown :stored 1} (second (:time retracted)))))
      (testing "retracting a premise leaves the answers the KB that never stated it gives"
        (doseq [[kk [never after]] retracted] (is (= never after) (str kk " retracted")))))))

(tu/deftest-kb a-value-existing-in-a-named-time-disjoint-from-the-context-time-reads-unknown
  (declare-cxtimefn! kb)
  (tu/with-terms [Albert FirstbornChildFn CxStory P1 P2 Never]
    (v/assert kb (list 'reifiable_function FirstbornChildFn) U M)
    (two-piece-existence! kb P1 P2 Never)
    (v/assert kb (list 'cxTimeOf CxStory P1) U M)
    (v/assert kb (list 'result FirstbornChildFn 'human) CxStory M)
    (let [E (list FirstbornChildFn Albert)
          k (nat/constant-for nat-read/nat-namespace E)]
      (v/assert kb (list 'person E) CxStory M)
      (v/assert kb (list 'timeOf E P2) U M)
      (testing "the membership is placed in the context's time slice and the disjoint existence hides it there"
        (is (= 1 (count (stored-contexts kb 'human k))))
        (is (= :unknown (verdict kb (list 'human k) (slice CxStory P1)))))
      (testing "and no slice at their intersection is minted"
        (is (nil? (nat/existing-context kb (list 'CxTimeFn CxStory (list 'TimeIntersectionFn P1 P2)))))))))

(tu/deftest-kb a-birth-date-bounds-the-result-membership-in-every-arrival-order
  (declare-cxtimefn! kb)
  (tu/with-terms [Albert FirstbornChildFn]
    (v/assert kb (list 'reifiable_function FirstbornChildFn) U M)
    (let [E (list FirstbornChildFn Albert)
          k (nat/constant-for nat-read/nat-namespace E)
          {:keys [orders retracted]}
          (every-order-and-retraction
           kb {:decl  #(v/assert kb (list 'result FirstbornChildFn 'human) U M)
               :birth #(v/assert kb (list 'birthDate E '(MonthFn 1902 1)) U M)
               :app   #(v/assert kb (list 'person E) U M)}
           k E #(result-membership-verdicts kb 'human k))]
      (testing "every arrival order of the declaration, the birth and the application agrees"
        (is (= #{{:1890 :unknown :1903 :true}} orders)))
      (testing "retracting a premise leaves the answers the KB that never stated it gives"
        (doseq [[kk [never after]] retracted] (is (= never after) (str kk " retracted")))))))

(tu/deftest-kb a-stated-bound-of-a-piece-bounds-the-result-membership-in-every-order
  (declare-cxtimefn! kb)
  (tu/with-terms [Albert FirstbornChildFn CxStory P1 P2 Exists]
    (v/assert kb (list 'reifiable_function FirstbornChildFn) U M)
    (doseq [s [(list 'time_interval P1) (list 'time_interval P2) (list 'intermittent_time Exists)
               (list 'partOf P1 Exists) (list 'partOf P2 Exists)]]
      (v/assert kb s U M))
    (v/assert kb (list 'cxTimeOf CxStory Exists) U M)
    (v/assert kb (list 'result FirstbornChildFn 'human) CxStory M)
    (let [E (list FirstbornChildFn Albert)
          k (nat/constant-for nat-read/nat-namespace E)
          {:keys [orders retracted]}
          (every-order-and-retraction
           kb {:bounds #(mapv (fn [s] (v/assert kb s U M))
                              [(list 'startOf P1 '(InstantFn 2000 1 1 0 0 0))
                               (list 'endOf P1 '(InstantFn 2000 1 2 0 0 0))
                               (list 'startOf P2 '(InstantFn 2000 1 3 0 0 0))
                               (list 'endOf P2 '(InstantFn 2000 1 4 0 0 0))])
               :start  #(v/assert kb (list 'startDate E '(MonthFn 2000 1)) U M)
               :app    #(v/assert kb (list 'person E) CxStory M)}
           k E #(hash-map :p1 (verdict kb (list 'human k) (slice CxStory P1))
                          :p2 (verdict kb (list 'human k) (slice CxStory P2))
                          :gap (verdict kb (list 'human k) (slice CxStory gap-moment))))]
      (testing "the pieces' bounds arriving after the application still bound the read in each piece"
        (is (= #{{:p1 :true :p2 :true :gap :unknown}} orders)))
      (testing "retracting a premise leaves the answers the KB that never stated it gives"
        (doseq [[kk [never after]] retracted] (is (= never after) (str kk " retracted")))))))

(tu/deftest-kb a-genlcx-edge-bounds-the-result-membership-for-the-declaring-context
  (tu/with-terms [Albert FirstbornChildFn CxA CxParent]
    (v/assert kb (list 'reifiable_function FirstbornChildFn) U M)
    (let [E (list FirstbornChildFn Albert)
          k (nat/constant-for nat-read/nat-namespace E)
          {:keys [orders retracted]}
          (every-order-and-retraction
           kb {:decl  #(v/assert kb (list 'result FirstbornChildFn 'human) CxA M)
               :start #(v/assert kb (list 'startDate E '(MonthFn 1902 1)) CxParent M)
               :app   #(v/assert kb (list 'person E) CxA M)
               :edge  #(v/assert kb (list 'genlCx CxA CxParent) U M)}
           k E #(hash-map :1890 (verdict kb (list 'human k) (slice CxA '(DatetimeFn "1890")))
                          :1903 (verdict kb (list 'human k) (slice CxA '(DatetimeFn "1903")))))]
      (testing "the bound the edge makes visible to the declaring context bounds the membership in every order"
        (is (= #{{:1890 :unknown :1903 :true}} orders)))
      (testing "retracting the edge leaves the unbounded read"
        (is (= {:1890 :true :1903 :true} (second (:edge retracted)))))
      (testing "retracting a premise leaves the answers the KB that never stated it gives"
        (doseq [[kk [never after]] retracted] (is (= never after) (str kk " retracted")))))))

(tu/deftest-kb the-existence-check-reads-a-bound-from-the-context-it-holds-in
  (declare-cxtimefn! kb)
  (tu/with-terms [Albert Ann FirstbornChildFn CxBio CxOther]
    (v/assert kb (list 'reifiable_function FirstbornChildFn) U M)
    (let [E (list FirstbornChildFn Albert)
          k (nat/constant-for nat-read/nat-namespace E)]
      (v/assert kb (list 'result FirstbornChildFn 'human) CxBio M)
      (doseq [x [E Ann]]
        (v/assert kb (list 'startDate x '(MonthFn 1902 1)) CxBio M)
        (v/assert kb (list 'endDate x '(YearFn 1950)) CxOther M))
      (v/assert kb (list 'person E) CxBio M)
      (v/assert kb (list 'human Ann) (slice CxBio '(DatetimeFn "1890")))
      (v/assert kb (list 'human Ann) (slice CxBio '(DatetimeFn "1960")))
      (testing "a bound the declaring context sees bounds the membership, and one it does not see does not"
        (is (= :unknown (verdict kb (list 'human k) (slice CxBio '(DatetimeFn "1890")))))
        (is (= :true (verdict kb (list 'human k) (slice CxBio '(DatetimeFn "1960"))))))
      (testing "the existence check reads the same bounds from the fact's context"
        (is (= :unknown (verdict kb (list 'human Ann) (slice CxBio '(DatetimeFn "1890")))))
        (is (= :true (verdict kb (list 'human Ann) (slice CxBio '(DatetimeFn "1960")))))))))

(tu/deftest-kb a-fact-in-a-bounded-context-is-read-only-where-the-readers-time-overlaps
  (doseq [order [:time-first :fact-first]]
    (tu/with-terms [Ann CxStory]
      (v/assert kb (list 'context CxStory) U)
      (v/assert kb (list 'startDate Ann '(YearFn 1900)) U M)
      (let [time (fn [] (v/assert kb (list 'cxTimeOf CxStory '(YearFn 2000)) U M))
            fact (fn [] (v/assert kb (list 'human Ann) CxStory M))]
        (if (= order :time-first) (do (time) (fact)) (do (fact) (time)))
        (let [h (v/handle-of kb (list 'human Ann) CxStory)]
          (testing (str order)
            (is (= :true (verdict kb (list 'human Ann) CxStory)))
            (is (= :true (verdict kb (list 'human Ann) (slice CxStory '(YearFn 2000)))))
            (is (= :true (verdict kb (list 'human Ann) (slice CxStory '(MonthFn 2000 6)))))
            (is (= :unknown (verdict kb (list 'human Ann) (slice CxStory '(YearFn 1950)))))
            (is (= :unknown (verdict kb (list 'human Ann) (slice CxStory '(YearFn 2001)))))
            (is (not (v/ask? kb (list 'human Ann) (slice CxStory '(YearFn 2001))))))
          (testing (str order " keeps the fact's label and justifications")
            (is (true? (v/believed? kb h)))
            (is (some? (v/why kb h)))))))))

(tu/deftest-kb a-forever-reader-sees-a-fact-in-a-bounded-context
  (tu/with-terms [Ann CxStory CxSub]
    (v/assert kb (list 'context CxStory) U)
    (v/assert kb (list 'genlCx CxSub CxStory) U M)
    (v/assert kb (list 'cxTimeOf CxStory '(YearFn 2000)) U M)
    (v/assert kb (list 'startDate Ann '(YearFn 1900)) U M)
    (v/assert kb (list 'human Ann) CxStory M)
    (testing "a reader whose time is Forever sees the fact"
      (is (= :true (verdict kb (list 'human Ann) (slice CxStory 'Forever))))
      (is (= :true (verdict kb (list 'human Ann) CxSub))))
    (testing "and a reader below it with a disjoint time does not"
      (is (= :unknown (verdict kb (list 'human Ann) (slice CxSub '(YearFn 2001))))))))

(tu/deftest-kb a-fact-in-a-monad-is-unaffected-by-the-time-filter
  (tu/with-terms [Ann Bob CxStory]
    (v/assert kb (list 'context CxStory) U)
    (v/assert kb (list 'startDate Ann '(YearFn 1900)) U M)
    (v/assert kb (list 'startDate Bob '(YearFn 1900)) U M)
    (v/assert kb (list 'human Ann) U M)
    (v/assert kb (list 'human Bob) CxStory M)
    (testing "a fact in CxUniverse and a fact in a monad with no stated time are visible at every slice"
      (doseq [c [(slice CxStory '(YearFn 1950)) (slice CxStory '(YearFn 2001))]]
        (is (= :true (verdict kb (list 'human Ann) c)))
        (is (= :true (verdict kb (list 'human Bob) c)))))))

(tu/deftest-kb a-stated-time-of-forever-leaves-the-time-filter-off
  (tu/with-terms [CxStory]
    (v/assert kb (list 'context CxStory) U)
    (is (false? (res/time-filter-active? kb)) "the loaded CxRealWorld states only Forever")
    (v/assert kb (list 'cxTimeOf CxStory 'Forever) U M)
    (is (false? (res/time-filter-active? kb)) "Forever overlaps every time")
    (v/assert kb (list 'cxTimeOf CxStory '(YearFn 2000)) U M)
    (is (true? (res/time-filter-active? kb)) "a stated time other than Forever")))

(tu/deftest-kb retracting-a-context-time-restores-the-answer-a-kb-without-it-gives
  (doseq [order [:time-first :fact-first]]
    (tu/with-terms [Ann CxStory]
      (v/assert kb (list 'context CxStory) U)
      (v/assert kb (list 'startDate Ann '(YearFn 1900)) U M)
      (let [time (fn [] (v/assert kb (list 'cxTimeOf CxStory '(YearFn 2000)) U M))
            fact (fn [] (v/assert kb (list 'human Ann) CxStory M))]
        (if (= order :time-first) (do (time) (fact)) (do (fact) (time)))
        (is (= :unknown (verdict kb (list 'human Ann) (slice CxStory '(YearFn 2001)))))
        (v/retract! kb (v/handle-of kb (list 'cxTimeOf CxStory '(YearFn 2000)) U))
        (testing (str order " after the time is retracted")
          (is (= :true (verdict kb (list 'human Ann) (slice CxStory '(YearFn 2001))))))))))

(tu/deftest-kb a-firing-that-used-a-fact-hidden-by-time-is-withdrawn
  (tu/with-terms [Ann CxStory mortal doomed]
    (v/assert kb (list 'context CxStory) U)
    (v/assert kb (list 'set/forwardRule (list 'implies (list 'human '?x) (list mortal '?x))) U M)
    (v/assert kb (list 'set/backwardRule (list 'implies (list 'human '?x) (list doomed '?x))) U M)
    (v/assert kb (list 'startDate Ann '(YearFn 1900)) U M)
    (v/assert kb (list 'human Ann) CxStory M)
    (v/assert kb (list 'cxTimeOf CxStory '(YearFn 2000)) U M)
    (testing "the fact and the conclusion the forward firing drew from it hold in the context's year"
      (is (= :true (verdict kb (list 'human Ann) (slice CxStory '(YearFn 2000)))))
      (is (= :true (verdict kb (list mortal Ann) (slice CxStory '(YearFn 2000))))))
    (testing "neither is visible at a reader whose time does not overlap"
      (is (= :unknown (verdict kb (list 'human Ann) (slice CxStory '(YearFn 2001)))))
      (is (= :unknown (verdict kb (list mortal Ann) (slice CxStory '(YearFn 2001))))))
    (testing "the backward chain finds no answer at a reader whose time does not overlap"
      (is (seq (v/prove kb (list doomed Ann) (slice CxStory '(YearFn 2000)))))
      (is (empty? (v/prove kb (list doomed Ann) (slice CxStory '(YearFn 2001))))))))

(tu/deftest-kb a-forward-rule-does-not-fire-on-a-fact-its-context-cannot-see-through-time
  (tu/with-terms [CxNarrow CxWide Ann flagged]
    (v/assert kb (list 'context CxWide) U)
    (v/assert kb (list 'context CxNarrow) U)
    (v/assert kb (list 'genlCx CxNarrow CxWide) U M)
    (v/assert kb (list 'cxTimeOf CxWide '(YearFn 2000)) U M)
    (v/assert kb (list 'cxTimeOf CxNarrow '(YearFn 1800)) U M)
    (v/assert kb (list 'set/forwardRule (list 'implies (list 'human '?x) (list flagged '?x)))
              CxNarrow M)
    (v/assert kb (list 'human Ann) CxWide M)
    (testing "the rule's context cannot read the fact through its time"
      (is (= :unknown (verdict kb (list 'human Ann) CxNarrow))))
    (testing "so the forward rule draws no conclusion there"
      (is (= :unknown (verdict kb (list flagged Ann) CxNarrow)))
      (is (not (v/ask? kb (list flagged Ann) CxNarrow))))))

(tu/deftest-kb a-timeOf-that-leaves-no-overlap-does-not-throw
  (declare-cxtimefn! kb)
  (tu/with-terms [Albert FirstbornChildFn CxStory P1 P2 P3 P4 ExistsA ExistsB]
    (v/assert kb (list 'reifiable_function FirstbornChildFn) U M)
    (two-piece-existence! kb P1 P2 ExistsA)
    (v/assert kb (list 'intermittent_time ExistsB) U M)
    (doseq [p [P3 P4]]
      (v/assert kb (list 'time_interval p) U M)
      (v/assert kb (list 'partOf p ExistsB) U M))
    (v/assert kb (list 'startOf P3 '(InstantFn 2000 2 1 0 0 0)) U M)
    (v/assert kb (list 'endOf P3 '(InstantFn 2000 2 2 0 0 0)) U M)
    (v/assert kb (list 'startOf P4 '(InstantFn 2000 4 1 0 0 0)) U M)
    (v/assert kb (list 'endOf P4 '(InstantFn 2000 4 2 0 0 0)) U M)
    (v/assert kb (list 'cxTimeOf CxStory ExistsA) U M)
    (v/assert kb (list 'result FirstbornChildFn 'human) CxStory M)
    (let [E (list FirstbornChildFn Albert)
          k (nat/constant-for nat-read/nat-namespace E)
          stored #(stored-contexts kb 'human k)]
      (v/assert kb (list 'person E) CxStory M)
      (is (= 2 (count (v/sentexes-matching kb (list 'human k) '?ctx))))
      (testing "a disjoint existence is stored and the membership stays in the context's time slices, unknown at the slice its existence misses"
        (let [before (stored)]
          (v/assert kb (list 'timeOf E ExistsB) U M)
          (is (true? (v/ask? kb (list 'timeOf k ExistsB) U)))
          (is (= before (stored)))
          (is (= 2 (count (v/sentexes-matching kb (list 'human k) '?ctx))))
          (is (= :unknown (verdict kb (list 'human k) (slice CxStory P1)))))))))

(tu/deftest-kb a-bound-stated-in-a-bounded-context-hides-the-piece-it-does-not-cover
  (declare-cxtimefn! kb)
  (doseq [order [:time-first :fact-first]]
    (tu/with-terms [Albert FirstbornChildFn CxStory P1 P2 P3 ExistsA ExistsB]
      (v/assert kb (list 'reifiable_function FirstbornChildFn) U M)
      (two-piece-existence! kb P1 P2 ExistsA)
      (v/assert kb (list 'intermittent_time ExistsB) U M)
      (v/assert kb (list 'time_interval P3) U M)
      (v/assert kb (list 'partOf P1 ExistsB) U M)
      (v/assert kb (list 'partOf P3 ExistsB) U M)
      (v/assert kb (list 'startOf P3 '(InstantFn 2000 2 1 0 0 0)) U M)
      (v/assert kb (list 'endOf P3 '(InstantFn 2000 2 2 0 0 0)) U M)
      (v/assert kb (list 'cxTimeOf CxStory ExistsA) U M)
      (v/assert kb (list 'result FirstbornChildFn 'human) CxStory M)
      (let [E    (list FirstbornChildFn Albert)
            k    (nat/constant-for nat-read/nat-namespace E)
            read (fn [] {:p1 (verdict kb (list 'human k) (slice CxStory P1))
                         :p2 (verdict kb (list 'human k) (slice CxStory P2))
                         :p3 (verdict kb (list 'human k) (slice CxStory P3))})
            fact #(v/assert kb (list 'person E) CxStory M)
            time #(v/assert kb (list 'timeOf E ExistsB) CxStory M)]
        (if (= order :time-first) (do (time) (fact)) (do (fact) (time)))
        (testing (str order)
          (is (= {:p1 :true :p2 :unknown :p3 :unknown} (read)))
          (is (true? (v/ask? kb (list 'timeOf k ExistsB) CxStory))))))))

(tu/deftest-kb a-result-declaration-in-two-timed-contexts-places-the-same-in-every-order
  (doseq [order [:story-first :other-first]]
    (tu/with-terms [Albert FirstbornChildFn CxStory CxOther]
      (v/assert kb (list 'reifiable_function FirstbornChildFn) U M)
      (v/assert kb (list 'context CxStory) U)
      (v/assert kb (list 'context CxOther) U)
      (v/assert kb (list 'cxTimeOf CxStory '(YearFn 2000)) U M)
      (v/assert kb (list 'cxTimeOf CxOther '(MonthFn 2000 6)) U M)
      (doseq [c (if (= order :story-first) [CxStory CxOther] [CxOther CxStory])]
        (v/assert kb (list 'result FirstbornChildFn 'human) c M))
      (v/assert kb (list 'person (list FirstbornChildFn Albert)) U M)
      (let [k (nat/constant-for nat-read/nat-namespace (list FirstbornChildFn Albert))]
        (testing (str order)
          (is (true? (v/ask? kb (list 'human k) (slice CxStory '(YearFn 2000)))))
          (is (true? (v/ask? kb (list 'human k) (slice CxOther '(MonthFn 2000 6)))))
          (is (= 2 (count (v/sentexes-matching kb (list 'human k) '?ctx)))))))))

(tu/deftest-kb the-default-monad-slice-reads-the-same-as-a-cxuniverse-slice
  (declare-cxtimefn! kb)
  (tu/with-terms [Albert FirstbornChildFn]
    (v/assert kb (list 'reifiable_function FirstbornChildFn) U M)
    (let [E (list FirstbornChildFn Albert)
          k (nat/constant-for nat-read/nat-namespace E)
          read (fn [] {:universe (result-membership-verdicts kb 'human k)
                       :monad {:1890 (verdict kb (list 'human k) (slice '(DatetimeFn "1890")))
                               :1903 (verdict kb (list 'human k) (slice '(DatetimeFn "1903")))}})
          {:keys [orders retracted]}
          (every-order-and-retraction
           kb {:decl  #(v/assert kb (list 'result FirstbornChildFn 'human) U M)
               :bound #(v/assert kb (list 'startDate E '(MonthFn 1902 1)) U M)
               :app   #(v/assert kb (list 'person E) U M)}
           k E read)]
      (testing "every arrival order answers the same in a slice of CxMonad and of CxUniverse"
        (is (= #{{:universe {:1890 :unknown :1903 :true}
                  :monad {:1890 :unknown :1903 :true}}} orders)))
      (testing "retracting a premise leaves the same answers in both monads"
        (doseq [[kk [never after]] retracted] (is (= never after) (str kk " retracted")))))))

(tu/deftest-kb a-bound-stated-in-a-deployment-context-bounds-the-membership-for-a-reader-that-sees-it
  (declare-cxtimefn! kb)
  (tu/with-terms [Albert FirstbornChildFn CxTra CxDesk CxForge]
    (doseq [c [CxTra CxDesk CxForge]] (v/assert kb (list 'context c) U))
    (v/assert kb (list 'genlCx CxDesk CxTra) U M)
    (v/assert kb (list 'genlCx CxForge CxTra) U M)
    (v/assert kb (list 'reifiable_function FirstbornChildFn) U M)
    (let [E (list FirstbornChildFn Albert)
          k (nat/constant-for nat-read/nat-namespace E)
          read (fn [] {:desk-2023 (verdict kb (list 'human k) (slice CxDesk '(MonthFn 2023 6)))
                       :desk-2024 (verdict kb (list 'human k) (slice CxDesk '(MonthFn 2024 6)))
                       :forge-2023 (verdict kb (list 'human k) (slice CxForge '(MonthFn 2023 6)))
                       :stored (stored-contexts kb 'human k)})
          {:keys [orders retracted]}
          (every-order-and-retraction
           kb {:decl  #(v/assert kb (list 'result FirstbornChildFn 'human) CxTra M)
               :bound #(v/assert kb (list 'startDate E '(MonthFn 2024 1)) CxDesk M)
               :app   #(v/assert kb (list 'person E) CxDesk M)}
           k E read)]
      (testing "the bound in CxDesk hides the membership from a reader that sees CxDesk and not from the sibling reader in CxForge"
        (is (= #{{:desk-2023 :unknown :desk-2024 :true :forge-2023 :true :stored #{CxTra}}} orders)))
      (testing "retracting the bound changes the read with no stored row moving"
        (is (= {:desk-2023 :true :desk-2024 :true :forge-2023 :true :stored #{CxTra}}
               (second (:bound retracted)))))
      (testing "retracting a premise leaves the answers the KB that never stated it gives"
        (doseq [[kk [never after]] retracted] (is (= never after) (str kk " retracted")))))))

(tu/deftest-kb a-monotonic-membership-is-filtered-at-the-read
  (declare-cxtimefn! kb)
  (tu/with-terms [Ann CxStory]
    (v/assert kb (list 'context CxStory) U)
    (v/assert kb (list 'startDate Ann '(MonthFn 1902 1)) U M)
    (let [h (v/assert kb (list 'human Ann) CxStory M)]
      (testing "a monotonic membership reads unknown in a slice before the value exists and true in one after"
        (is (= :unknown (verdict kb (list 'human Ann) (slice CxStory '(DatetimeFn "1890")))))
        (is (= :true (verdict kb (list 'human Ann) (slice CxStory '(DatetimeFn "1903"))))))
      (testing "the fact stays believed with no defeat or clash"
        (is (true? (v/believed? kb h)))
        (is (not-any? #(contains? (:nogood %) h) (concat (v/conflicts kb) (v/contradictions kb))))))))

(tu/deftest-kb an-eternal-result-type-is-not-bounded-by-existence
  (declare-cxtimefn! kb)
  (tu/with-terms [Albert FirstbornChildFn CxTra CxDesk q]
    (doseq [c [CxTra CxDesk]] (v/assert kb (list 'context c) U))
    (v/assert kb (list 'genlCx CxDesk CxTra) U M)
    (v/assert kb (list 'reifiable_function FirstbornChildFn) U M)
    (v/assert kb (list 'unary_predicate q) U M)
    (v/assert kb (list 'time_invariant_relation q) U M)
    (v/assert kb (list 'disjoint q 'sempiternal) U M)
    (v/assert kb (list 'eternal_predicate q) U M)
    (v/assert kb (list 'result FirstbornChildFn q) CxTra M)
    (let [E (list FirstbornChildFn Albert)
          k (nat/constant-for nat-read/nat-namespace E)]
      (v/assert kb (list 'startDate E '(MonthFn 2024 1)) CxDesk M)
      (v/assert kb (list 'person E) CxDesk M)
      (testing "the membership of an eternal result type reads true in a slice before the value's start"
        (is (= :true (verdict kb (list q k) (slice CxDesk '(MonthFn 2023 6)))))
        (is (= :true (verdict kb (list q k) (slice CxTra '(MonthFn 2023 6))))))
      (testing "the membership is stored in the declaring context's monad"
        (is (= #{CxTra} (stored-contexts kb q k)))))))

(defn- named-year-2000!
  "Make `t` a named time interval covering the year 2000, its bounds stated as instants."
  [kb t]
  (v/assert kb (list 'time_interval t) U M)
  (v/assert kb (list 'startOf t '(InstantFn 2000 1 1 0 0 0)) U M)
  (v/assert kb (list 'endOf t '(InstantFn 2001 1 1 0 0 0)) U M))

(tu/deftest-kb a-bounded-context-time-defeats-a-fact-for-every-orderable-time-shape
  (doseq [shape [:named :meet :after :intermittent]]
    (tu/with-terms [Ann CxStory CtxTime P1 P2 Exists]
      (v/assert kb (list 'context CxStory) U)
      (case shape
        :named        (do (named-year-2000! kb CtxTime)
                          (v/assert kb (list 'cxTimeOf CxStory CtxTime) U M))
        :meet         (v/assert kb (list 'cxTimeOf CxStory
                                         (list 'TimeIntersectionFn '(YearFn 2000) '(MonthFn 2000 6)))
                                U M)
        :after        (v/assert kb (list 'cxTimeOf CxStory
                                         (list 'IntervalAfterFn '(InstantFn 2000 1 1 0 0 0)))
                                U M)
        :intermittent (do (two-piece-existence! kb P1 P2 Exists)
                          (v/assert kb (list 'cxTimeOf CxStory Exists) U M)))
      (v/assert kb (list 'human Ann) CxStory)
      (v/assert kb (list 'startDate Ann '(YearFn 1902)) U M)
      (v/assert kb (list 'endDate Ann '(YearFn 1903)) U M)
      (testing (str shape)
        (is (not (v/ask? kb (list 'human Ann) CxStory)))
        (is (= :unknown (verdict kb (list 'human Ann) CxStory))))))
  (tu/with-terms [Ann CxStory CtxTime]
    (v/assert kb (list 'context CxStory) U)
    (named-year-2000! kb CtxTime)
    (v/assert kb (list 'cxTimeOf CxStory CtxTime) U M)
    (v/assert kb (list 'human Ann) CxStory)
    (v/assert kb (list 'startDate Ann '(YearFn 1999)) U M)
    (v/assert kb (list 'endDate Ann '(YearFn 2001)) U M)
    (testing "a named existence that overlaps the named context time leaves the fact in"
      (is (= :true (verdict kb (list 'human Ann) CxStory))))))

(tu/deftest-kb a-named-existence-interval-defeats-a-fact-in-a-timed-context
  (tu/with-terms [Ann CxStory LifeOfAnn]
    (v/assert kb (list 'context CxStory) U)
    (v/assert kb (list 'cxTimeOf CxStory '(YearFn 2000)) U M)
    (v/assert kb (list 'time_interval LifeOfAnn) U M)
    (v/assert kb (list 'startOf LifeOfAnn '(InstantFn 1902 1 1 0 0 0)) U M)
    (v/assert kb (list 'endOf LifeOfAnn '(InstantFn 1903 1 1 0 0 0)) U M)
    (v/assert kb (list 'human Ann) CxStory)
    (v/assert kb (list 'timeOf Ann LifeOfAnn) U M)
    (testing "the named existence, read through its stated bounds, misses the context time"
      (is (= :unknown (verdict kb (list 'human Ann) CxStory))))))

(tu/deftest-kb the-existence-defeat-rests-on-the-sempiternal-separation
  (tu/with-terms [p Ann CxStory]
    (v/assert kb (list 'unary_predicate p) U M)
    (v/assert kb (list 'time_invariant_relation p) U M)
    (v/assert kb (list 'context CxStory) U)
    (v/assert kb (list 'cxTimeOf CxStory '(YearFn 2000)) U M)
    (v/assert kb (list 'startDate Ann '(YearFn 1902)) U M)
    (v/assert kb (list 'endDate Ann '(YearFn 1903)) U M)
    (let [sep (v/assert kb (list 'disjoint p 'sempiternal) U M)
          v   (checks/existence-violation kb (list p Ann) CxStory)]
      (testing "the violation the defeat rests on names the separation from sempiternal"
        (is (some? v))
        (is (contains? (set (:because v)) sep))))))

(tu/deftest-kb the-existence-violation-names-the-offending-time
  (tu/with-terms [p Ann CxStory]
    (v/assert kb (list 'unary_predicate p) U M)
    (v/assert kb (list 'time_invariant_relation p) U M)
    (v/assert kb (list 'context CxStory) U)
    (v/assert kb (list 'cxTimeOf CxStory '(YearFn 1955)) U M)
    (v/assert kb (list 'cxTimeOf CxStory '(YearFn 2000)) U M)
    (v/assert kb (list 'startDate Ann '(YearFn 1950)) U M)
    (v/assert kb (list 'endDate Ann '(YearFn 1960)) U M)
    (v/assert kb (list 'disjoint p 'sempiternal) U M)
    (let [v (checks/existence-violation kb (list p Ann) CxStory)]
      (is (some? v))
      (is (= '(YearFn 2000) (:time v)) "the offending time, not the content-first one"))))

(tu/deftest-kb a-context-holding-a-non-eternal-fact-with-no-stated-time-is-a-time-slice
  (tu/with-terms [Ann CxStory]
    (v/assert kb (list 'context CxStory) U)
    (v/assert kb (list 'human Ann) CxStory)
    (testing "the context is inferred a non_eternal_time_slice_context, and so a time_slice_context"
      (is (true? (v/ask? kb (list 'non_eternal_time_slice_context CxStory) U)))
      (is (true? (v/ask? kb (list 'time_slice_context CxStory) U))))
    (testing "cxTimeOf answers no time, since the context covers an unknown bounded time"
      (is (empty? (v/ask kb (list 'cxTimeOf CxStory '?t) U)))
      (is (not (v/ask? kb (list 'cxTimeOf CxStory 'Forever) U))))))

(tu/deftest-kb a-stated-forever-clashes-with-the-inferred-time-slice
  (doseq [order [:time-first :fact-first]]
    (tu/with-terms [Ann CxStory]
      (v/assert kb (list 'context CxStory) U)
      (let [time-fact #(v/assert kb (list 'cxTimeOf CxStory 'Forever) U M)
            fact      #(v/assert kb (list 'human Ann) CxStory)]
        (if (= order :time-first) (do (time-fact) (fact)) (do (fact) (time-fact)))
        (testing (str order)
          (is (not (v/ask? kb (list 'time_slice_context CxStory) U)))
          (is (not (v/ask? kb (list 'human Ann) CxStory)))))))
  (tu/with-terms [CxStory]
    (v/assert kb (list 'context CxStory) U)
    (v/assert kb (list 'cxTimeOf CxStory 'Forever) U M)
    (testing "a direct assertion of the classification under a stated Forever is refused"
      (is (thrown-with-msg? clojure.lang.ExceptionInfo #"clashes"
                            (v/assert kb (list 'time_slice_context CxStory) U))))))

(tu/deftest-kb a-stated-bounded-time-replaces-the-inferred-time-slice
  (doseq [order [:time-first :fact-first]]
    (tu/with-terms [Ann CxStory]
      (v/assert kb (list 'context CxStory) U)
      (let [time-fact #(v/assert kb (list 'cxTimeOf CxStory '(YearFn 2000)) U M)
            fact      #(v/assert kb (list 'human Ann) CxStory)]
        (if (= order :time-first) (do (time-fact) (fact)) (do (fact) (time-fact)))
        (testing (str order)
          (is (true? (v/ask? kb (list 'non_eternal_time_slice_context CxStory) U)))
          (is (true? (v/ask? kb (list 'time_slice_context CxStory) U)))
          (is (= [{'?t '(YearFn 2000)}] (v/ask kb (list 'cxTimeOf CxStory '?t) U)))
          (is (true? (v/ask? kb (list 'human Ann) CxStory))))))))

(tu/deftest-kb retracting-the-fact-withdraws-the-inferred-time-slice
  (tu/with-terms [Ann CxStory]
    (v/assert kb (list 'context CxStory) U)
    (let [h (v/assert kb (list 'human Ann) CxStory)]
      (is (true? (v/ask? kb (list 'time_slice_context CxStory) U)))
      (v/retract! kb h)
      (is (not (v/ask? kb (list 'time_slice_context CxStory) U))))))

(tu/deftest-kb retracting-a-stated-time-restores-the-inferred-time-slice
  (tu/with-terms [Ann CxStory]
    (v/assert kb (list 'context CxStory) U)
    (v/assert kb (list 'human Ann) CxStory)
    (v/assert kb (list 'cxTimeOf CxStory 'Forever) U M)
    (is (not (v/ask? kb (list 'time_slice_context CxStory) U)))
    (v/retract! kb (v/handle-of kb (list 'cxTimeOf CxStory 'Forever) U))
    (testing "the fact and the inferred classification are believed again"
      (is (true? (v/ask? kb (list 'human Ann) CxStory)))
      (is (true? (v/ask? kb (list 'time_slice_context CxStory) U))))))

(tu/deftest-kb a-bounded-time-is-non-eternal-and-a-forever-time-is-not
  (tu/with-terms [CxStory]
    (v/assert kb (list 'context CxStory) U)
    (testing "a constant context with a stated bounded time is a non-eternal slice"
      (v/assert kb (list 'cxTimeOf CxStory '(YearFn 2000)) U M)
      (is (true? (v/ask? kb (list 'non_eternal_time_slice_context CxStory) U)))
      (is (true? (v/ask? kb (list 'time_slice_context CxStory) U)))))
  (tu/with-terms [CxStory]
    (v/assert kb (list 'context CxStory) U)
    (testing "a constant context stating Forever is neither a time slice nor non-eternal"
      (v/assert kb (list 'cxTimeOf CxStory 'Forever) U M)
      (is (not (v/ask? kb (list 'time_slice_context CxStory) U)))
      (is (not (v/ask? kb (list 'non_eternal_time_slice_context CxStory) U))))))

(tu/deftest-kb a-time-varying-fact-in-a-forever-context-is-defeated-in-every-arrival-order
  (testing "assert stores the fact and defeats it, whichever order the fact and Forever arrive"
    (doseq [order [:time-first :fact-first]]
      (tu/with-terms [p Ann CxStory]
        (v/assert kb (list 'context CxStory) U)
        (v/assert kb (list 'unary_predicate p) U M)
        (v/assert kb (list 'time_varying_relation p) U M)
        (let [time-fact #(v/assert kb (list 'cxTimeOf CxStory 'Forever) U M)
              fact      #(v/assert kb (list p Ann) CxStory)]
          (if (= order :time-first) (do (time-fact) (fact)) (do (fact) (time-fact)))
          (testing (str order)
            (is (not (v/ask? kb (list p Ann) CxStory))))))))
  (testing "try-assert refuses the fact into a context that already states Forever"
    (tu/with-terms [p Ann CxStory]
      (v/assert kb (list 'context CxStory) U)
      (v/assert kb (list 'unary_predicate p) U M)
      (v/assert kb (list 'time_varying_relation p) U M)
      (v/assert kb (list 'cxTimeOf CxStory 'Forever) U M)
      (is (thrown? clojure.lang.ExceptionInfo
                   (v/try-assert kb (list p Ann) CxStory))))))

(tu/deftest-kb a-derived-time-varying-fact-in-a-forever-context-is-defeated
  (tu/with-terms [p q Ann CxStory]
    (v/assert kb (list 'context CxStory) U)
    (v/assert kb (list 'unary_predicate p) U M)
    (v/assert kb (list 'time_varying_relation p) U M)
    (v/assert kb (list 'unary_predicate q) U M)
    (v/assert kb (list 'cxTimeOf CxStory 'Forever) U M)
    (v/assert kb (list 'q Ann) CxStory)
    (v/assert-rule kb (list (list 'q '?x)) (list 'p '?x) CxStory)
    (testing "the derived time-varying fact is defeated at the Forever context"
      (is (not (v/ask? kb (list p Ann) CxStory))))))

(tu/deftest-kb a-time-varying-result-is-not-placed-in-a-forever-context
  (declare-cxtimefn! kb)
  (tu/with-terms [Albert FirstbornChildFn q]
    (v/assert kb (list 'reifiable_function FirstbornChildFn) U M)
    (v/assert kb (list 'unary_predicate q) U M)
    (v/assert kb (list 'time_varying_relation q) U M)
    (let [E (list FirstbornChildFn Albert)
          k (nat/constant-for nat-read/nat-namespace E)]
      (testing "a result declaration in a Forever context places no membership of a time-varying type"
        (v/assert kb (list 'result FirstbornChildFn q) U M)
        (v/assert kb (list 'startDate E '(MonthFn 1902 1)) U M)
        (is (not (v/ask? kb (list q k) U))))
      (testing "a result declaration in a bounded context places the membership there"
        (let [y2000 (slice '(DatetimeFn "2000"))]
          (v/assert kb (list 'result FirstbornChildFn q) y2000 M)
          (is (true? (v/ask? kb (list q k) y2000))))))))

(tu/deftest-kb the-inferred-time-slice-holds-in-every-arrival-order
  (doseq [order (tu/permutations [:unary :invariant :separation :fact])]
    (tu/with-terms [p Ann CxStory]
      (v/assert kb (list 'context CxStory) U)
      (doseq [k order]
        (case k
          :unary      (v/assert kb (list 'unary_predicate p) U M)
          :invariant  (v/assert kb (list 'time_invariant_relation p) U M)
          :separation (v/assert kb (list 'disjoint p 'sempiternal) U M)
          :fact       (v/assert kb (list p Ann) CxStory)))
      (is (true? (v/ask? kb (list 'time_slice_context CxStory) U))
          (str order)))))

(tu/deftest-kb retracting-any-premise-of-the-inferred-time-slice-gives-the-answer-without-it
  (doseq [k [:unary :invariant :separation :fact]]
    (tu/with-terms [p Ann CxStory]
      (v/assert kb (list 'context CxStory) U)
      (let [premises {:unary      #(v/assert kb (list 'unary_predicate p) U M)
                      :invariant  #(v/assert kb (list 'time_invariant_relation p) U M)
                      :separation #(v/assert kb (list 'disjoint p 'sempiternal) U M)
                      :fact       #(v/assert kb (list p Ann) CxStory)}
            handles  (atom {})
            answer   #(v/ask? kb (list 'time_slice_context CxStory) U)
            build!   (fn [ks] (reset! handles (into {} (map (fn [kk] [kk ((premises kk))])) ks)))
            clear!   (fn [] (doseq [[_ h] @handles] (v/retract! kb h)) (reset! handles {}))]
        (build! (remove #{k} (keys premises)))
        (let [without (answer)]
          (clear!)
          (build! (keys premises))
          (let [present   (answer)
                _         (v/retract! kb (get @handles k))
                _         (swap! handles dissoc k)
                retracted (answer)]
            (clear!)
            (testing (str k)
              (is (= without retracted))
              (is (not= present without))))))))
  (testing "a stated Forever is the counter-premise: retracting it restores the inference"
    (tu/with-terms [Ann CxStory]
      (v/assert kb (list 'context CxStory) U)
      (v/assert kb (list 'human Ann) CxStory)
      (let [without (v/ask? kb (list 'time_slice_context CxStory) U)
            h       (v/assert kb (list 'cxTimeOf CxStory 'Forever) U M)
            present (v/ask? kb (list 'time_slice_context CxStory) U)]
        (v/retract! kb h)
        (let [retracted (v/ask? kb (list 'time_slice_context CxStory) U)]
          (is (= without retracted))
          (is (not= present without)))))))

(tu/deftest-kb a-fact-not-believed-in-its-context-infers-no-time-slice
  (doseq [order [:fact-first :denial-first]]
    (tu/with-terms [Ann CxStory]
      (v/assert kb (list 'context CxStory) U)
      (let [fact   #(v/assert kb (list 'human Ann) CxStory)
            denial #(v/assert kb (list 'not (list 'human Ann)) CxStory M)
            nh     (if (= order :fact-first) (do (fact) (denial)) (let [n (denial)] (fact) n))]
        (testing (str order " a monotonic denial defeats the fact, so no slice is inferred")
          (is (= :false (verdict kb (list 'human Ann) CxStory)))
          (is (not (v/ask? kb (list 'time_slice_context CxStory) U))))
        (v/retract! kb nh)
        (testing (str order " retracting the denial gives the answer of a KB that never stated it")
          (is (true? (v/ask? kb (list 'time_slice_context CxStory) U)))))))
  (tu/with-terms [Ann CxStory]
    (v/assert kb (list 'context CxStory) U)
    (v/assert kb (list 'human Ann) CxStory)
    (let [e (v/assert kb (list 'except (list 'ist CxStory (list 'human Ann))) CxStory)]
      (testing "an except stated in the fact's context hides it there, so no slice is inferred"
        (is (not (v/ask? kb (list 'time_slice_context CxStory) U))))
      (v/retract! kb e)
      (testing "retracting the except gives the answer of a KB that never stated it"
        (is (true? (v/ask? kb (list 'time_slice_context CxStory) U)))))))

(tu/deftest-kb an-existence-bound-seen-through-a-genlcx-edge-defeats-in-every-arrival-order
  (doseq [order (tu/permutations [:edge :bound :time :fact])]
    (tu/with-terms [Ann CxStory CxBio]
      (v/assert kb (list 'context CxStory) U)
      (v/assert kb (list 'context CxBio) U)
      (let [premises {:edge  #(v/assert kb (list 'genlCx CxStory CxBio) U)
                      :bound #(v/assert kb (list 'startDate Ann '(YearFn 1950)) CxBio M)
                      :time  #(v/assert kb (list 'cxTimeOf CxStory '(YearFn 1900)) U M)
                      :fact  #(v/assert kb (list 'human Ann) CxStory)}
            hs       (into {} (map (fn [k] [k ((premises k))])) order)]
        (is (= :unknown (verdict kb (list 'human Ann) CxStory)) (str order))
        (v/retract! kb (:edge hs))
        (is (= :true (verdict kb (list 'human Ann) CxStory))
            (str order " the edge retracted answers as a KB without it")))))
  (doseq [order [:edge-first :edge-last]]
    (tu/with-terms [p Ann CxStory CxTheory]
      (v/assert kb (list 'context CxStory) U)
      (v/assert kb (list 'context CxTheory) U)
      (let [edge #(v/assert kb (list 'genlCx CxStory CxTheory) U)
            _    (when (= order :edge-first) (edge))
            _    (doseq [s [(list 'unary_predicate p) (list 'time_invariant_relation p)
                            (list 'disjoint p 'sempiternal)]]
                   (v/assert kb s CxTheory M))
            _    (v/assert kb (list p Ann) CxStory)
            eh   (if (= order :edge-last) (edge) (v/handle-of kb (list 'genlCx CxStory CxTheory) U))]
        (testing (str order " a classification seen through the edge infers the slice")
          (is (true? (v/ask? kb (list 'time_slice_context CxStory) U))))
        (v/retract! kb eh)
        (testing (str order " the edge retracted answers as a KB without it")
          (is (not (v/ask? kb (list 'time_slice_context CxStory) U))))))))

(tu/deftest-kb a-bound-stated-by-a-spec-of-startdate-defeats-in-every-arrival-order
  (doseq [order (tu/permutations [:edge :bound :time :fact])]
    (tu/with-terms [Ann CxStory bornIn]
      (v/assert kb (list 'context CxStory) U)
      (v/assert kb (list 'arity bornIn 2) U M)
      (let [premises {:edge  #(v/assert kb (list 'genl bornIn 'startDate) U M)
                      :bound #(v/assert kb (list bornIn Ann '(YearFn 1950)) U M)
                      :time  #(v/assert kb (list 'cxTimeOf CxStory '(YearFn 1900)) U M)
                      :fact  #(v/assert kb (list 'human Ann) CxStory)}
            hs       (into {} (map (fn [k] [k ((premises k))])) order)]
        (is (= :unknown (verdict kb (list 'human Ann) CxStory)) (str order))
        (v/retract! kb (:edge hs))
        (is (= :true (verdict kb (list 'human Ann) CxStory))
            (str order " the edge retracted answers as a KB without it"))))))

(tu/deftest-kb retracting-any-premise-of-an-existence-defeat-gives-the-answer-without-it
  (doseq [k [:unary :invariant :separation :bound :time :fact]]
    (tu/with-terms [p Ann CxStory]
      (v/assert kb (list 'context CxStory) U)
      (let [premises {:unary      #(v/assert kb (list 'unary_predicate p) U M)
                      :invariant  #(v/assert kb (list 'time_invariant_relation p) U M)
                      :separation #(v/assert kb (list 'disjoint p 'sempiternal) U M)
                      :bound      #(v/assert kb (list 'startDate Ann '(YearFn 1950)) U M)
                      :time       #(v/assert kb (list 'cxTimeOf CxStory '(YearFn 1900)) U M)
                      :fact       #(v/assert kb (list p Ann) CxStory)}
            handles  (atom {})
            answer   #(verdict kb (list p Ann) CxStory)
            build!   (fn [ks] (reset! handles (into {} (map (fn [kk] [kk ((premises kk))])) ks)))
            clear!   (fn [] (doseq [[_ h] @handles] (v/retract! kb h)) (reset! handles {}))]
        (build! (remove #{k} (keys premises)))
        (let [without (answer)]
          (clear!)
          (build! (keys premises))
          (let [present   (answer)
                _         (v/retract! kb (get @handles k))
                _         (swap! handles dissoc k)
                retracted (answer)]
            (clear!)
            (testing (str k)
              (is (= :unknown present))
              (is (= without retracted)))))))))

(tu/deftest-kb an-existence-defeat-and-a-placed-nogood-over-one-fact-withdraw-independently
  (doseq [first-out [:time :denial]]
    (tu/with-terms [Ann CxStory]
      (v/assert kb (list 'context CxStory) U)
      (v/assert kb (list 'startDate Ann '(YearFn 1950)) U M)
      (let [hs {:time   (v/assert kb (list 'cxTimeOf CxStory '(YearFn 1900)) U M)
                :fact   (v/assert kb (list 'human Ann) CxStory)
                :denial (v/assert kb (list 'not (list 'human Ann)) CxStory M)}
            other ({:time :denial :denial :time} first-out)]
        (v/retract! kb (hs first-out))
        (testing (str first-out " retracted: the other defeat still removes the fact")
          (is (not (v/ask? kb (list 'human Ann) CxStory))))
        (v/retract! kb (hs other))
        (testing (str "both retracted: the fact is believed")
          (is (= :true (verdict kb (list 'human Ann) CxStory))))))))

(tu/deftest-kb a-fact-in-a-named-year-slice-holds-in-a-named-month-and-is-unknown-the-named-next-year
  ;; The reified twin of a-fact-in-a-year-slice-holds-in-its-months-and-is-unknown-the-next-year.
  ;; The calendar fields say that January starts 2000, that 2000 meets 2001 and that
  ;; January is before 2001, so those are the relations stated between the names.
  (declare-cxtimefn! kb)
  (tu/with-terms [p Y2000 Jan2000 Y2001]
    (times! kb [Y2000 Jan2000 Y2001] []
            ['starts Jan2000 Y2000] ['subintervalOf Jan2000 Y2000]
            ['meets Y2000 Y2001] ['before Jan2000 Y2001])
    (let [y2000 (slice Y2000)
          jan   (slice Jan2000)
          y2001 (slice Y2001)]
      (v/assert kb (list p) y2000)
      (tu/with-terms [q r]
        (v/assert kb (list q) y2001)
        (v/assert kb (list r) jan)
        (testing "p stated for the named 2000 is true there and in the named January"
          (is (= :true (verdict kb (list p) y2000)))
          (is (= :true (verdict kb (list p) jan))))
        (testing "and unknown in the named 2001: neither p nor its negation answers there"
          (is (= :unknown (verdict kb (list p) y2001)))
          (is (not (v/ask? kb (list 'not (list p)) y2001))))))))

(tu/deftest-kb a-fact-in-a-year-slice-holds-at-an-instant-inside-it-and-is-unknown-at-an-instant-of-the-next-year
  ;; The point twin of a-fact-in-a-year-slice-holds-in-its-months-and-is-unknown-the-next-year:
  ;; a moment of 2000 in place of January, and a moment of 2001 in place of 2001.
  (declare-cxtimefn! kb)
  (tu/with-terms [p]
    (let [y2000    (slice '(DatetimeFn "2000"))
          noon     (slice '(InstantFn 2000 6 1 12 0 0))
          noon2001 (slice '(InstantFn 2001 6 1 12 0 0))]
      (v/assert kb (list p) y2000)
      (tu/with-terms [q r]
        (v/assert kb (list q) noon2001)
        (v/assert kb (list r) noon)
        (testing "p stated for 2000 is true in 2000 and at a moment of 2000"
          (is (= :true (verdict kb (list p) y2000)))
          (is (= :true (verdict kb (list p) noon))))
        (testing "and unknown at a moment of 2001: neither p nor its negation answers there"
          (is (= :unknown (verdict kb (list p) noon2001)))
          (is (not (v/ask? kb (list 'not (list p)) noon2001))))))))

(tu/deftest-kb a-fact-in-a-super-monads-slice-holds-along-its-sub-monad-and-is-unknown-along-an-unrelated-monad
  ;; The monad-dimension twin of a-fact-in-a-year-slice-holds-in-its-months-and-is-unknown-the-next-year:
  ;; the sub-monad takes the month's place and an unrelated monad the next year's.
  (declare-cxtimefn! kb)
  (tu/with-terms [p CxSuper CxSub CxOther]
    (monads! kb CxSuper CxSub CxOther)
    (v/assert kb (list 'genlCx CxSub CxSuper) U)
    (let [sup   (slice CxSuper '(DatetimeFn "2000"))
          sub   (slice CxSub '(DatetimeFn "2000"))
          other (slice CxOther '(DatetimeFn "2000"))]
      (v/assert kb (list p) sup)
      (tu/with-terms [q r]
        (v/assert kb (list q) other)
        (v/assert kb (list r) sub)
        (testing "p stated along the super-monad is true there and along the sub-monad"
          (is (= :true (verdict kb (list p) sup)))
          (is (= :true (verdict kb (list p) sub))))
        (testing "and unknown along the unrelated monad: neither p nor its negation answers there"
          (is (= :unknown (verdict kb (list p) other)))
          (is (not (v/ask? kb (list 'not (list p)) other))))))))

(tu/deftest-kb a-fact-stated-unsliced-holds-in-every-year-slice
  ;; The KB has no "eternal" context: `atemporal` is a type (core.txt). The nearest is a fact
  ;; stated unsliced in CxUniverse, which every context sees, a cx/ slice no edge names
  ;; included (docs/contexts.md, "CxUniverse is the implicit root").
  (declare-cxtimefn! kb)
  (tu/with-terms [p q r]
    (let [y2000 (slice '(DatetimeFn "2000"))
          jan   (slice '(DatetimeFn "2000-01"))]
      (v/assert kb (list p) U)
      (let [k (cx-of kb (v/assert kb (list q) y2000))]
        (v/assert kb (list r) jan)
        (testing "the 2000 slice sees CxUniverse, and p stated there is true in 2000"
          (is (true? (v/sees? kb k U)))
          (is (true? (v/ask? kb (list p) y2000)))
          (is (= :true (verdict kb (list p) y2000))))
        (testing "and in January 2000, with nobody wiring either slice by hand"
          (is (true? (v/ask? kb (list p) jan))))))))

(tu/deftest-kb a-fact-stated-unsliced-holds-in-every-year-slice-along-a-monad-placed-by-genlmonad
  ;; The genlMonad twin of a-fact-stated-unsliced-holds-in-every-year-slice: the slices are
  ;; along a fresh monad a stated genlCx places under CxWell, where the original's are along
  ;; CxMonad.
  (declare-cxtimefn! kb)
  (tu/with-terms [p q r CxStory]
    (v/assert kb (list 'genlCx CxStory 'CxWell) U)
    (let [y2000 (slice CxStory '(DatetimeFn "2000"))
          jan   (slice CxStory '(DatetimeFn "2000-01"))]
      (v/assert kb (list p) U)
      (let [k (cx-of kb (v/assert kb (list q) y2000))]
        (v/assert kb (list r) jan)
        (testing "the 2000 slice sees CxUniverse, and p stated there is true in 2000"
          (is (true? (v/sees? kb k U)))
          (is (true? (v/ask? kb (list p) y2000)))
          (is (= :true (verdict kb (list p) y2000))))
        (testing "and in January 2000, with nobody wiring either slice by hand"
          (is (true? (v/ask? kb (list p) jan))))))))

(tu/deftest-kb a-fact-in-cxwells-year-slice-holds-that-year-along-every-monad-below-cxwell
  ;; The monad-dimension twin of a-fact-stated-unsliced-holds-in-every-year-slice.  The
  ;; original states a fact at no time in particular, along the root, and reads it at
  ;; years; this states one at a year along CxWell, the monad every other monad here sits
  ;; under, and reads it at that year along two monads below it, and at a month of it.
  (declare-cxtimefn! kb)
  (tu/with-terms [p q CxStory]
    (v/assert kb (list 'genlCx CxStory 'CxWell) U)
    (let [top   (cx-of kb (v/assert kb (list p) (slice 'CxWell '(DatetimeFn "2000"))))
          story (cx-of kb (v/assert kb (list q) (slice CxStory '(DatetimeFn "2000"))))]
      (testing "the 2000 slice along CxStory sees the 2000 slice along CxWell, and p stated there is true"
        (is (true? (v/sees? kb story top)))
        (is (true? (v/ask? kb (list p) (slice CxStory '(DatetimeFn "2000")))))
        (is (= :true (verdict kb (list p) (slice CxStory '(DatetimeFn "2000"))))))
      (testing "and along CxMonad, and at January 2000 along either"
        (is (true? (v/ask? kb (list p) (slice '(DatetimeFn "2000")))))
        (is (true? (v/ask? kb (list p) (slice CxStory '(DatetimeFn "2000-01")))))
        (is (true? (v/ask? kb (list p) (slice '(DatetimeFn "2000-01")))))))))

(tu/deftest-kb a-slice-along-a-monad-under-cxwell-sees-cxwell-and-not-the-reverse
  ;; (d) CxWell is the shipped bottom anchor, below CxChange.  CxMonad sits under it
  ;; (declare-cxtimefn!), and (contextArgGenlCx CxTimeFn 1) places a slice along CxMonad
  ;; under CxMonad, so the slice sees CxWell through its monad.  The reverse stays closed:
  ;; a fact true in 2000 need not be true in general.
  (declare-cxtimefn! kb)
  (tu/with-terms [p q]
    (let [y2000 (slice '(DatetimeFn "2000"))]
      (v/assert kb (list p) 'CxWell)
      (v/assert kb (list q) y2000)
      (testing "a CxWell fact is visible from the 2000 slice"
        (is (true? (v/ask? kb (list p) y2000))))
      (testing "a 2000-slice fact is not visible from CxWell"
        (is (not (v/ask? kb (list q) 'CxWell)))))))

(tu/deftest-kb a-slice-along-a-monad-genlmonad-below-cxwell-sees-cxwell-and-not-the-reverse
  ;; The genlMonad twin of a-slice-along-a-monad-under-cxwell-sees-cxwell-and-not-the-reverse:
  ;; the slice is along a fresh monad a stated genlCx places under CxWell, where the
  ;; original's is along CxMonad.
  (declare-cxtimefn! kb)
  (tu/with-terms [p q CxStory]
    (v/assert kb (list 'genlCx CxStory 'CxWell) U)
    (let [y2000 (slice CxStory '(DatetimeFn "2000"))]
      (v/assert kb (list p) 'CxWell)
      (v/assert kb (list q) y2000)
      (testing "a CxWell fact is visible from the 2000 slice"
        (is (true? (v/ask? kb (list p) y2000))))
      (testing "a 2000-slice fact is not visible from CxWell"
        (is (not (v/ask? kb (list q) 'CxWell)))))))

(tu/deftest-kb sibling-month-slices-do-not-see-each-other
  ;; (e) January and February are siblings: neither is a subinterval of the other, so the
  ;; producer orders neither under the other, and each sees only its own facts and the
  ;; year's.
  (declare-cxtimefn! kb)
  (tu/with-terms [p q r]
    (let [year (slice '(YearFn 2000))
          jan  (slice '(MonthFn 2000 1))
          feb  (slice '(MonthFn 2000 2))]
      (v/assert kb (list r) year)
      (v/assert kb (list p) jan)
      (v/assert kb (list q) feb)
      (testing "each month sees the year"
        (is (true? (v/ask? kb (list r) jan)))
        (is (true? (v/ask? kb (list r) feb))))
      (testing "and neither month sees the other's facts"
        (is (not (v/ask? kb (list p) feb)))
        (is (not (v/ask? kb (list q) jan)))))))

(tu/deftest-kb sibling-named-month-slices-do-not-see-each-other
  ;; The reified twin of sibling-month-slices-do-not-see-each-other: each named month is a
  ;; stated subinterval of the named year, and January meets February.
  (declare-cxtimefn! kb)
  (tu/with-terms [p q r Y2000 Jan2000 Feb2000]
    (times! kb [Y2000 Jan2000 Feb2000] []
            ['starts Jan2000 Y2000] ['subintervalOf Jan2000 Y2000]
            ['during Feb2000 Y2000] ['subintervalOf Feb2000 Y2000]
            ['meets Jan2000 Feb2000])
    (let [year (slice Y2000)
          jan  (slice Jan2000)
          feb  (slice Feb2000)]
      (v/assert kb (list r) year)
      (v/assert kb (list p) jan)
      (v/assert kb (list q) feb)
      (testing "each named month sees the named year"
        (is (true? (v/ask? kb (list r) jan)))
        (is (true? (v/ask? kb (list r) feb))))
      (testing "and neither month sees the other's facts"
        (is (not (v/ask? kb (list p) feb)))
        (is (not (v/ask? kb (list q) jan)))))))

(tu/deftest-kb two-instant-slices-in-one-year-each-see-the-year-and-not-each-other
  ;; The point twin of sibling-month-slices-do-not-see-each-other: two moments of 2000 in
  ;; place of two of its months.  Two distinct moments are ordered, never nested, so
  ;; neither slice is under the other.
  (declare-cxtimefn! kb)
  (tu/with-terms [p q r]
    (let [year (slice '(YearFn 2000))
          jan  (slice '(InstantFn 2000 1 15 12 0 0))
          feb  (slice '(InstantFn 2000 2 15 12 0 0))]
      (v/assert kb (list r) year)
      (v/assert kb (list p) jan)
      (v/assert kb (list q) feb)
      (testing "each moment's slice sees the year"
        (is (true? (v/ask? kb (list r) jan)))
        (is (true? (v/ask? kb (list r) feb))))
      (testing "and neither sees the other's facts"
        (is (not (v/ask? kb (list p) feb)))
        (is (not (v/ask? kb (list q) jan)))))))

(defn- written-twice
  "Write one fact into the context `first`, then one into `second`: `[k1 k2 seen]`, the
  `cx/` constants the two writes reified to, and which context sees the other's fact."
  [kb first second]
  (tu/with-terms [p q]
    (let [k1 (cx-of kb (v/assert kb (list p) first))
          k2 (cx-of kb (v/assert kb (list q) second))]
      [k1 k2 {:first-sees-second?  (boolean (v/ask? kb (list q) first))
              :second-sees-first?  (boolean (v/ask? kb (list p) second))}])))

(defn- two-spellings
  "Write one fact into the `first` spelling of January 2000, then one into the `second`,
  and report which sees the other's fact (`written-twice`)."
  [kb first second]
  (let [[k1 k2 seen] (written-twice kb first second)]
    (assoc seen :distinct? (not= k1 k2))))

(defn- one-class?
  "Are the `cx/` constants `k1` and `k2` one class: is `k2` among the answers to
  `(equals k1 ?k)` in CxUniverse?"
  [kb k1 k2]
  (contains? (set (map #(get % '?k) (v/query kb (list 'equals k1 '?k) U))) k2))

(tu/deftest-kb two-spellings-of-one-month-see-each-others-facts
  ;; (MonthFn 2000 1) and (DatetimeFn "2000-01") name one interval, and time.txt's
  ;; (contextArgCalendarSpelling CxTimeFn 2) respells the slot's time before it reifies
  ;; (docs/context-nat.md), so one month sees its own facts whichever way it is spelled.
  ;; Whether the two are one context is two-spellings-of-one-month-name-one-context.
  (declare-cxtimefn! kb)
  (testing "MonthFn written first: each spelling sees the other's fact"
    (is (= {:first-sees-second? true :second-sees-first? true}
           (dissoc (two-spellings kb (slice '(MonthFn 2000 1)) (slice '(DatetimeFn "2000-01")))
                   :distinct?))))
  (tu/with-terms [CxOther]
    (v/assert kb (list 'genlCx CxOther 'CxWell) U)
    (testing "DatetimeFn written first, along a fresh monad so both slices are new: the same"
      (is (= {:first-sees-second? true :second-sees-first? true}
             (dissoc (two-spellings kb (slice CxOther '(DatetimeFn "2000-01"))
                                    (slice CxOther '(MonthFn 2000 1)))
                     :distinct?))))))

(tu/deftest-kb two-names-of-one-interval-see-each-others-facts
  ;; The reified twin of two-spellings-of-one-month-see-each-others-facts.  The two names
  ;; are stated intervalEqual and subintervalOf both ways at :monotonic, so the producer
  ;; derives the slices' equality (docs/context-nat.md).  No spelling reads a name's fields.
  (declare-cxtimefn! kb)
  (tu/with-terms [JanA JanB]
    (times! kb [JanA JanB] [])
    (stated! kb ['intervalEqual JanA JanB] ['subintervalOf JanA JanB] ['subintervalOf JanB JanA])
    (testing "JanA written first: each name sees the other's fact"
      (is (= {:first-sees-second? true :second-sees-first? true}
             (dissoc (two-spellings kb (slice JanA) (slice JanB)) :distinct?))))
    (tu/with-terms [CxOther]
      (v/assert kb (list 'genlCx CxOther 'CxWell) U)
      (testing "JanB written first, along a fresh monad so both slices are new: the same"
        (is (= {:first-sees-second? true :second-sees-first? true}
               (dissoc (two-spellings kb (slice CxOther JanB) (slice CxOther JanA))
                       :distinct?)))))))

(tu/deftest-kb two-names-stated-equal-of-one-interval-see-each-others-facts
  (declare-cxtimefn! kb)
  (doseq [eq-first? [false true]]
    (tu/with-terms [JanA JanB p q]
      (times! kb [JanA JanB] [])
      (let [eq   #(v/assert kb (list 'equals JanA JanB) U)
            h    (when eq-first? (eq))
            _    (v/assert kb (list p) (slice JanA))
            _    (v/assert kb (list q) (slice JanB))
            h    (or h (eq))
            seen (fn [] (vec (for [s [p q] n [JanA JanB]] (boolean (v/ask? kb (list s) (slice n))))))]
        (testing (if eq-first?
                   "the equality first; a write through the slot it rewrites lands in the home's slice"
                   "the equality last, and retracted")
          (is (= [true true true true] (seen)))
          (when-not eq-first?
            (v/retract! kb h)
            (is (= [true false false true] (seen)))))))))

(tu/deftest-kb two-spellings-of-one-moment-see-each-others-facts
  ;; The point twin of two-spellings-of-one-month-see-each-others-facts.  An InstantFn term
  ;; is a moment's one calendar spelling, and the start of a calendar term is another
  ;; spelling of a moment (time.txt): (StartFn (MonthFn 2000 1)) is midnight at the start
  ;; of 2000, the moment (InstantFn 2000 1 1 0 0 0) names.  One moment sees its own facts
  ;; whichever way it is spelled.
  (declare-cxtimefn! kb)
  (let [instant '(InstantFn 2000 1 1 0 0 0)
        start   '(StartFn (MonthFn 2000 1))]
    (testing "InstantFn written first: each spelling sees the other's fact"
      (is (= {:first-sees-second? true :second-sees-first? true}
             (dissoc (two-spellings kb (slice instant) (slice start)) :distinct?))))
    (tu/with-terms [CxOther]
      (v/assert kb (list 'genlCx CxOther 'CxWell) U)
      (testing "StartFn written first, along a fresh monad so both slices are new: the same"
        (is (= {:first-sees-second? true :second-sees-first? true}
               (dissoc (two-spellings kb (slice CxOther start) (slice CxOther instant))
                       :distinct?)))))))

(tu/deftest-kb two-names-of-one-monad-see-each-others-facts
  ;; The monad-dimension twin of two-spellings-of-one-month-see-each-others-facts.  The
  ;; second arrival order uses a fresh year, so both slices are new, where the original
  ;; uses a fresh monad.  The third states the equality after a fact in each name's slice
  ;; (docs/equality.md, "Two names of one context").
  (declare-cxtimefn! kb)
  (tu/with-terms [CxA CxB]
    (monads! kb CxA CxB)
    (v/assert kb (list 'equals CxA CxB) U)
    (testing "CxA written first: each name's slice sees the other's fact"
      (is (= {:first-sees-second? true :second-sees-first? true}
             (dissoc (two-spellings kb (slice CxA '(YearFn 2000)) (slice CxB '(YearFn 2000)))
                     :distinct?))))
    (testing "CxB written first, at a fresh year: the same"
      (is (= {:first-sees-second? true :second-sees-first? true}
             (dissoc (two-spellings kb (slice CxB '(YearFn 2001)) (slice CxA '(YearFn 2001)))
                     :distinct?)))))
  (tu/with-terms [CxA CxB p q]
    (monads! kb CxA CxB)
    (v/assert kb (list p) (slice CxA '(YearFn 2000)))
    (v/assert kb (list q) (slice CxB '(YearFn 2000)))
    (v/assert kb (list 'equals CxA CxB) U)
    (testing "the equality stated last: each name's slice sees both facts"
      (is (= [true true true true]
             (for [m [CxA CxB] f [p q]] (boolean (v/ask? kb (list f) (slice m '(YearFn 2000))))))))))

(tu/deftest-kb a-slice-sees-its-monad-and-the-monad-does-not-see-the-slice
  ;; `CxStory` in `(CxTimeFn CxStory T)` is the dimension (docs/context-nat.md). A monad
  ;; context's time is unbounded (issue #181), so it contains every slice's time, and
  ;; (contextArgGenlCx CxTimeFn 1) places a slice under the context it slices. The reverse
  ;; stays closed: what holds in 2000 need not hold in the story at large.
  (declare-cxtimefn! kb)
  (tu/with-terms [p q CxStory]
    (let [y2000 (slice CxStory '(DatetimeFn "2000"))]
      (v/assert kb (list 'genlCx CxStory 'CxWell) U)
      (v/assert kb (list p) CxStory)
      (v/assert kb (list q) y2000)
      (testing "a fact stated in the monad is visible from the monad's 2000 slice"
        (is (true? (v/ask? kb (list p) y2000))))
      (testing "and a slice's fact is not in the monad"
        (is (not (v/ask? kb (list q) CxStory)))))))

(tu/deftest-kb slices-along-two-monads-do-not-see-each-other
  ;; Two slices that differ in the monad argument are ordered only by a genlMonad between
  ;; the monads, and none holds here, so the same year along two monads are two unrelated
  ;; contexts, and a month along one does not see the year along the other.
  (declare-cxtimefn! kb)
  (tu/with-terms [p CxNorth CxSouth]
    (v/assert kb (list p) (slice CxNorth '(DatetimeFn "2000")))
    (tu/with-terms [q r]
      (v/assert kb (list q) (slice CxSouth '(DatetimeFn "2000")))
      (v/assert kb (list r) (slice CxSouth '(DatetimeFn "2000-01")))
      (testing "the same year along another monad does not see p"
        (is (not (v/ask? kb (list p) (slice CxSouth '(DatetimeFn "2000"))))))
      (testing "nor does a month along another monad"
        (is (not (v/ask? kb (list p) (slice CxSouth '(DatetimeFn "2000-01")))))))))

(tu/deftest-kb slices-along-two-monads-keyed-by-named-times-do-not-see-each-other
  ;; The reified twin of slices-along-two-monads-do-not-see-each-other: the year and the
  ;; month are named intervals with a stated subintervalOf, which orders slices along one
  ;; monad and not across two.
  (declare-cxtimefn! kb)
  (tu/with-terms [p CxNorth CxSouth Y2000 Jan2000]
    (times! kb [Y2000 Jan2000] [] ['starts Jan2000 Y2000] ['subintervalOf Jan2000 Y2000])
    (v/assert kb (list p) (slice CxNorth Y2000))
    (tu/with-terms [q r]
      (v/assert kb (list q) (slice CxSouth Y2000))
      (v/assert kb (list r) (slice CxSouth Jan2000))
      (testing "the same named year along another monad does not see p"
        (is (not (v/ask? kb (list p) (slice CxSouth Y2000)))))
      (testing "nor does the named month along another monad"
        (is (not (v/ask? kb (list p) (slice CxSouth Jan2000))))))))

(tu/deftest-kb slices-along-two-monads-under-one-super-monad-see-its-slices-and-not-each-other
  ;; The twin of slices-along-two-monads-do-not-see-each-other in which the two monads
  ;; share a super-monad.  Sharing one relates neither to the other, so the original's
  ;; isolation still holds, and each monad's slices now also see the super-monad's slices
  ;; at the same or a wider time.  sibling-sub-monads-each-see-their-super-monad-and-not-each-other
  ;; asks the same at one time; this one keeps the original's month as well.
  (declare-cxtimefn! kb)
  (tu/with-terms [p s m CxSuper CxNorth CxSouth]
    (doseq [c [CxSuper CxNorth CxSouth]] (v/assert kb (list 'genlCx c 'CxWell) U))
    (v/assert kb (list 'genlCx CxNorth CxSuper) U)
    (v/assert kb (list 'genlCx CxSouth CxSuper) U)
    (v/assert kb (list p) (slice CxNorth '(DatetimeFn "2000")))
    (v/assert kb (list s) (slice CxSuper '(DatetimeFn "2000")))
    (v/assert kb (list m) (slice CxSuper '(DatetimeFn "2000-01")))
    (tu/with-terms [q r]
      (v/assert kb (list q) (slice CxSouth '(DatetimeFn "2000")))
      (v/assert kb (list r) (slice CxSouth '(DatetimeFn "2000-01")))
      (testing "the same year along the other sub-monad does not see p"
        (is (not (v/ask? kb (list p) (slice CxSouth '(DatetimeFn "2000"))))))
      (testing "nor does a month along the other sub-monad"
        (is (not (v/ask? kb (list p) (slice CxSouth '(DatetimeFn "2000-01"))))))
      (testing "the year along each sub-monad sees the super-monad's year"
        (is (true? (v/ask? kb (list s) (slice CxNorth '(DatetimeFn "2000")))))
        (is (true? (v/ask? kb (list s) (slice CxSouth '(DatetimeFn "2000"))))))
      (testing "the month along a sub-monad sees the super-monad's year and month"
        (is (true? (v/ask? kb (list s) (slice CxSouth '(DatetimeFn "2000-01")))))
        (is (true? (v/ask? kb (list m) (slice CxSouth '(DatetimeFn "2000-01"))))))
      (testing "and the super-monad's slices see neither sub-monad's facts"
        (is (not (v/ask? kb (list p) (slice CxSuper '(DatetimeFn "2000")))))
        (is (not (v/ask? kb (list r) (slice CxSuper '(DatetimeFn "2000-01")))))))))

(tu/deftest-kb instant-slices-along-two-monads-do-not-see-each-other
  ;; The point twin of slices-along-two-monads-do-not-see-each-other: a moment of 2000 in
  ;; place of its January.
  (declare-cxtimefn! kb)
  (tu/with-terms [p CxNorth CxSouth]
    (v/assert kb (list p) (slice CxNorth '(DatetimeFn "2000")))
    (tu/with-terms [q r]
      (v/assert kb (list q) (slice CxSouth '(DatetimeFn "2000")))
      (v/assert kb (list r) (slice CxSouth '(InstantFn 2000 6 1 12 0 0)))
      (testing "the same year along another monad does not see p"
        (is (not (v/ask? kb (list p) (slice CxSouth '(DatetimeFn "2000"))))))
      (testing "nor does a moment of that year along another monad"
        (is (not (v/ask? kb (list p) (slice CxSouth '(InstantFn 2000 6 1 12 0 0)))))))))

(tu/deftest-kb slices-keyed-by-two-unrelated-named-times-do-not-see-each-other
  ;; The time-dimension twin of slices-along-two-monads-do-not-see-each-other: two named
  ;; intervals with nothing stated between them are as unrelated as two monads with
  ;; nothing stated between them, so the same monad at the two times is two unrelated
  ;; contexts, and a named subinterval of one does not see the other.
  (declare-cxtimefn! kb)
  (tu/with-terms [p North South SouthPart]
    (times! kb [North South SouthPart] [] ['subintervalOf SouthPart South])
    (v/assert kb (list p) (slice North))
    (tu/with-terms [q r]
      (v/assert kb (list q) (slice South))
      (v/assert kb (list r) (slice SouthPart))
      (testing "control: the subinterval's slice sees its own interval's"
        (is (true? (v/ask? kb (list q) (slice SouthPart)))))
      (testing "the other named time does not see p"
        (is (not (v/ask? kb (list p) (slice South)))))
      (testing "nor does a named subinterval of it"
        (is (not (v/ask? kb (list p) (slice SouthPart))))))))

(tu/deftest-kb partially-overlapping-slices-and-their-intersection
  ;; The overlap and the intersection are given as Allen relations between named intervals.
  ;; finishes and starts place AprJun's start and end inside JanJun's and AprSep's, so the
  ;; order over time points puts the intersection slice under both. The same question
  ;; with bounds is two-partially-overlapping-ranges-and-their-intersection.
  (declare-cxtimefn! kb)
  (v/add-reasoner kb :allen)
  (tu/with-terms [p q r JanJun AprSep AprJun]
    (let [h1   (slice JanJun)
          h2   (slice AprSep)
          both (slice AprJun)]
      (v/assert kb (list p) h1)
      (v/assert kb (list q) h2)
      (v/assert kb (list r) both)
      (v/assert kb (list 'overlaps JanJun AprSep) U)
      (v/assert kb (list 'finishes AprJun JanJun) U)
      (v/assert kb (list 'starts AprJun AprSep) U)
      (testing "control: the Allen prover entails that the intersection is inside both"
        (is (true? (v/ask? kb (list 'subintervalOf AprJun JanJun) U)))
        (is (true? (v/ask? kb (list 'subintervalOf AprJun AprSep) U))))
      (testing "neither overlapping slice sees the other's facts"
        (is (not (v/ask? kb (list q) h1)))
        (is (not (v/ask? kb (list p) h2))))
      (testing "the intersection slice sees both, on the entailed subintervalOf alone"
        (is (true? (v/ask? kb (list p) both)))
        (is (true? (v/ask? kb (list q) both))))
      (testing "and neither overlapping slice sees the intersection's own fact"
        (is (not (v/ask? kb (list r) h1)))
        (is (not (v/ask? kb (list r) h2)))))))

(tu/deftest-kb a-narrative-in-a-time-slice-gets-the-event-calculus
  ;; CxChange is wired under CxUniverse and above CxWell, and CxMonad sits under CxWell,
  ;; so a slice along CxMonad reads CxChange's inertia rules through its monad, and the
  ;; rules run over a narrative written into the slice.
  (declare-cxtimefn! kb)
  (tu/with-terms [StateFn Thing Start T1 T2]
    (let [ctx (slice '(DatetimeFn "2000"))
          f   (list StateFn Thing)]
      (v/assert kb (list 'result StateFn 'fluent) U)
      (doseq [s [(list 'time_point T1) (list 'time_point T2) (list 'instantBefore T1 T2)
                 (list 'event Start) (list 'happens Start T1)
                 (list 'initiates Start f T1)]]
        (v/assert kb s ctx))
      (testing "CxChange inertia runs over the narrative: the started state holds at T2"
        (is (true? (v/query? kb (list 'holdsAt f T2) ctx {:max-depth 3})))))))

(tu/deftest-kb a-narrative-dated-by-calendar-moments-in-a-time-slice-gets-the-event-calculus
  ;; The calendar twin of a-narrative-in-a-time-slice-gets-the-event-calculus: the two
  ;; named moments become InstantFn moments inside 2000, and what the original states of
  ;; them (each a time_point, the first before the second) is stated of these.
  (declare-cxtimefn! kb)
  (tu/with-terms [StateFn Thing Start]
    (let [ctx (slice '(DatetimeFn "2000"))
          f   (list StateFn Thing)
          t1  '(InstantFn 2000 3 1 12 0 0)
          t2  '(InstantFn 2000 9 1 12 0 0)]
      (v/assert kb (list 'result StateFn 'fluent) U)
      (doseq [s [(list 'time_point t1) (list 'time_point t2) (list 'instantBefore t1 t2)
                 (list 'event Start) (list 'happens Start t1)
                 (list 'initiates Start f t1)]]
        (v/assert kb s ctx))
      (testing "CxChange inertia runs over the dated narrative: the started state holds at the later moment"
        (is (true? (v/query? kb (list 'holdsAt f t2) ctx {:max-depth 3})))))))

(tu/deftest-kb a-narrative-in-a-slice-along-a-monad-placed-by-genlmonad-gets-the-event-calculus
  ;; The genlMonad twin of a-narrative-in-a-time-slice-gets-the-event-calculus: the
  ;; slice's monad reaches CxWell, and through it CxChange, by a stated genlCx.
  (declare-cxtimefn! kb)
  (tu/with-terms [StateFn Thing Start T1 T2 CxStory]
    (v/assert kb (list 'genlCx CxStory 'CxWell) U)
    (let [ctx (slice CxStory '(DatetimeFn "2000"))
          f   (list StateFn Thing)]
      (v/assert kb (list 'result StateFn 'fluent) U)
      (doseq [s [(list 'time_point T1) (list 'time_point T2) (list 'instantBefore T1 T2)
                 (list 'event Start) (list 'happens Start T1)
                 (list 'initiates Start f T1)]]
        (v/assert kb s ctx))
      (testing "CxChange inertia runs over the narrative: the started state holds at T2"
        (is (true? (v/query? kb (list 'holdsAt f T2) ctx {:max-depth 3})))))))

(tu/deftest-kb a-rule-stated-in-a-year-slice-runs-in-its-month-slice
  ;; The time-dimension twin of a-narrative-in-a-time-slice-gets-the-event-calculus.  The
  ;; original reads rules stated above the slice's monad; this reads a rule stated at a
  ;; wider time along the same monad, which the month slice sees through the computed
  ;; edge, and it passes today.
  (declare-cxtimefn! kb)
  (tu/with-terms [blooms springHasCome Crocus]
    (let [year  (slice '(DatetimeFn "2000"))
          month (slice '(DatetimeFn "2000-03"))]
      (tu/with-terms [p] (v/assert kb (list p) year))
      (v/assert-rule kb [(list blooms '?x)] (list springHasCome '?x) year {:direction :backward})
      (v/assert kb (list blooms Crocus) month)
      (testing "the year's rule answers over the month's fact, from the month"
        (is (true? (v/query? kb (list springHasCome Crocus) month {:max-depth 3}))))
      (testing "and not from the year, which does not see the month's fact"
        (is (not (v/query? kb (list springHasCome Crocus) year {:max-depth 3})))))))

;; =========================================================================
;; The monad dimension — issue #181, and the isomorphism with time
;; =========================================================================
;; A context has a monad (which world, story or theory) and a time. `genlMonad` orders
;; monads the way `subintervalOf` orders times, and `genlCx` between two contexts is the
;; product: one sees another when its monad is genlMonad-below the other's and its time is
;; inside the other's. `CxMonadOfFn` and `CxTimeOfFn` take a context apart. Each test below
;; is the monad-side twin of a time-side test, named in its comment.  A `CxTimeFn` application
;; is a `time_slice_context` whose first argument is any context.

(tu/deftest-kb the-monad-vocabulary-is-declared-in-the-shipped-kb
  ;; Twin of cxtimefn-is-declared-in-the-shipped-kb.  Issue #181 asks for each of these.
  (testing "genlMonad, a binary relation ordering monads alone"
    (is (true? (v/query? kb '(arity genlMonad 2) U {:max-depth 3}))))
  (testing "time_slice_context, CxTimeFn's result type, is a context"
    (is (true? (v/ask? kb '(genl time_slice_context context) U)))
    (is (true? (v/ask? kb '(result CxTimeFn time_slice_context) U))))
  (testing "CxTimeFn's first argument is any context"
    (is (true? (v/ask? kb '(arg CxTimeFn 1 context) U)))
    (is (not (v/ask? kb '(genl monad_context context) U)) "monad_context is retired"))
  (testing "CxTimeOfFn and cxTimeOf, a context's temporal part, which is a time"
    (is (true? (v/ask? kb '(functionCorrespondingPredicate CxTimeOfFn cxTimeOf 2) U)))
    (is (true? (v/ask? kb '(result CxTimeOfFn time) U))))
  (testing "CxMonadOfFn and cxMonadOf, a context's monadic part, which is a context"
    (is (true? (v/ask? kb '(functionCorrespondingPredicate CxMonadOfFn cxMonadOf 2) U)))
    (is (true? (v/ask? kb '(result CxMonadOfFn context) U))))
  (testing "genlMonad orders two contexts"
    (is (true? (v/ask? kb '(arg genlMonad 1 context) U)))
    (is (true? (v/ask? kb '(arg genlMonad 2 context) U))))
  (testing "TimeIntersectionFn, the time several times have in common, which is a time"
    (is (true? (v/ask? kb '(functionCorrespondingPredicate TimeIntersectionFn timeIntersectionOf 1) U)))
    (is (true? (v/ask? kb '(argAndRest TimeIntersectionFn 1 time) U)))
    (is (true? (v/ask? kb '(result TimeIntersectionFn time) U)))
    (is (true? (v/ask? kb '(meetFunctionOf TimeIntersectionFn subtimeOf) U))))
  (testing "subtimeOf, one time within another, below partOf and above subintervalOf"
    (is (true? (v/ask? kb '(arg subtimeOf 1 time) U)))
    (is (true? (v/ask? kb '(genl subtimeOf partOf) U)))
    (is (true? (v/ask? kb '(genl subintervalOf subtimeOf) U)))))

(tu/deftest-kb a-slice-along-a-sub-monad-sees-the-same-time-along-its-super-monad
  ;; Twin of a-fact-in-a-year-slice-is-visible-from-its-month: the same time, with the
  ;; monad narrowing instead of the time.
  (declare-cxtimefn! kb)
  (tu/with-terms [p q CxSuper CxSub]
    (monads! kb CxSuper CxSub)
    (v/assert kb (list 'genlCx CxSub CxSuper) U)
    (let [sup (slice CxSuper '(YearFn 2000))
          sub (slice CxSub '(YearFn 2000))]
      (v/assert kb (list p) sup)
      (v/assert kb (list q) sub)
      (testing "2000 along the sub-monad sees 2000 along the super-monad"
        (is (true? (v/ask? kb (list p) sub))))
      (testing "and not the reverse"
        (is (not (v/ask? kb (list q) sup)))))))

(tu/deftest-kb a-slice-along-a-sub-monad-placed-by-genlcx-sees-the-same-time-along-its-super-monad
  ;; The genlCx twin of a-slice-along-a-sub-monad-sees-the-same-time-along-its-super-monad:
  ;; the two monads are ordered by a stated genlCx, which between two monad contexts is a
  ;; genlMonad (genlmonad-between-two-monad-contexts-is-their-genlcx).
  (declare-cxtimefn! kb)
  (tu/with-terms [p q CxSuper CxSub]
    (monads! kb CxSuper CxSub)
    (v/assert kb (list 'genlCx CxSub CxSuper) U)
    (let [sup (slice CxSuper '(YearFn 2000))
          sub (slice CxSub '(YearFn 2000))]
      (v/assert kb (list p) sup)
      (v/assert kb (list q) sub)
      (testing "2000 along the sub-monad sees 2000 along the super-monad"
        (is (true? (v/ask? kb (list p) sub))))
      (testing "and not the reverse"
        (is (not (v/ask? kb (list q) sup)))))))

(defn- computed-genlcx?
  "Does CxUniverse hold `(genlCx sub super)` as a stored sentex?  Nobody in these tests
  asserts a genlCx between two slices, so one that is there the producer materialized."
  [kb sub super]
  (boolean (seq (v/sentexes-matching kb (list 'genlCx sub super) U))))

(tu/deftest-kb a-slice-along-a-sub-monad-is-a-computed-spec-of-the-same-time-along-its-super-monad
  ;; Issue #181: time.txt's `(contextArgSubrelation CxTimeFn 1 genlMonad)` orders two
  ;; slices that differ only in the monad, as the position-2 declaration orders two that
  ;; differ only in the time.  Nothing here restates a CxTimeFn declaration, so the edge
  ;; comes from the shipped KB, and nobody asserts it.
  (tu/with-terms [p q CxA CxB]
    (monads! kb CxA CxB)
    (v/assert kb (list 'genlCx CxA CxB) U)
    (let [k-a (cx-of kb (v/assert kb (list p) (slice CxA '(YearFn 2000))))
          k-b (cx-of kb (v/assert kb (list q) (slice CxB '(YearFn 2000))))]
      (testing "(CxTimeFn CxA 2000) is a computed genlCx spec of (CxTimeFn CxB 2000)"
        (is (computed-genlcx? kb k-a k-b))
        (is (true? (v/sees? kb k-a k-b))))
      (testing "and not the reverse"
        (is (not (computed-genlcx? kb k-b k-a)))
        (is (not (v/sees? kb k-b k-a)))))))

(tu/deftest-kb slices-along-two-monads-with-no-genlmonad-between-them-are-not-ordered
  ;; The control for a-slice-along-a-sub-monad-is-a-computed-spec-of-the-same-time-along-its-super-monad:
  ;; the same two slices with no genlCx between the monads, so the position-1 declaration has no
  ;; evidence and orders neither way.
  (tu/with-terms [p q CxA CxB]
    (monads! kb CxA CxB)
    (let [k-a (cx-of kb (v/assert kb (list p) (slice CxA '(YearFn 2000))))
          k-b (cx-of kb (v/assert kb (list q) (slice CxB '(YearFn 2000))))]
      (testing "no genlCx edge either way between (CxTimeFn CxA 2000) and (CxTimeFn CxB 2000)"
        (is (not (computed-genlcx? kb k-a k-b)))
        (is (not (computed-genlcx? kb k-b k-a)))
        (is (not (v/sees? kb k-a k-b)))
        (is (not (v/sees? kb k-b k-a)))))))

(tu/deftest-kb a-slice-narrower-in-both-monad-and-time-is-a-spec-when-the-middle-slice-is-unwritten
  ;; (CxTimeFn CxA January 2000) and (CxTimeFn CxB 2000) differ at both declared positions,
  ;; and the producer orders them by the product.  This test names neither middle slice,
  ;; since writing into one would order the pair through it.
  (tu/with-terms [p q CxA CxB]
    (monads! kb CxA CxB)
    (v/assert kb (list 'genlCx CxA CxB) U)
    (let [k-a (cx-of kb (v/assert kb (list p) (slice CxA '(MonthFn 2000 1))))
          k-b (cx-of kb (v/assert kb (list q) (slice CxB '(YearFn 2000))))]
      (testing "(CxTimeFn CxA January 2000) sees (CxTimeFn CxB 2000)"
        (is (true? (v/sees? kb k-a k-b)))
        (is (true? (v/ask? kb (list q) (slice CxA '(MonthFn 2000 1))))))
      (testing "and not the reverse"
        (is (not (v/sees? kb k-b k-a)))))))

(tu/deftest-kb a-slice-sees-a-monad-two-genlmonad-steps-up
  ;; Twin of the entailed-containment half of
  ;; partially-overlapping-slices-and-their-intersection: the ordering is entailed
  ;; (genlMonad is transitive), not stated between the two monads the slices name.
  (declare-cxtimefn! kb)
  (tu/with-terms [p CxTop CxMid CxLow]
    (monads! kb CxTop CxMid CxLow)
    (v/assert kb (list 'genlCx CxLow CxMid) U)
    (v/assert kb (list 'genlCx CxMid CxTop) U)
    (tu/with-terms [q]
      (v/assert kb (list p) (slice CxTop '(YearFn 2000)))
      (v/assert kb (list q) (slice CxLow '(YearFn 2000)))
      (testing "2000 along CxLow sees 2000 along CxTop through CxMid"
        (is (true? (v/ask? kb (list 'genlMonad CxLow CxTop) U)))
        (is (true? (v/ask? kb (list p) (slice CxLow '(YearFn 2000)))))))))

(tu/deftest-kb a-slice-sees-a-monad-two-genlcx-steps-up
  ;; The genlCx twin of a-slice-sees-a-monad-two-genlmonad-steps-up.  genlCx is
  ;; transitive today, so the control is that the low monad sees the top one.
  (declare-cxtimefn! kb)
  (tu/with-terms [p CxTop CxMid CxLow]
    (monads! kb CxTop CxMid CxLow)
    (v/assert kb (list 'genlCx CxLow CxMid) U)
    (v/assert kb (list 'genlCx CxMid CxTop) U)
    (tu/with-terms [q]
      (v/assert kb (list p) (slice CxTop '(YearFn 2000)))
      (v/assert kb (list q) (slice CxLow '(YearFn 2000)))
      (testing "control: CxLow sees CxTop through CxMid"
        (is (true? (v/sees? kb CxLow CxTop))))
      (testing "2000 along CxLow sees 2000 along CxTop through CxMid"
        (is (true? (v/ask? kb (list p) (slice CxLow '(YearFn 2000)))))))))

(defn- product-pairs
  "For two monads, CxSub genlMonad-below CxSuper, and two times, `narrow` inside `wide`,
  write a fact into each of the four slices and return, for each ordered pair of distinct
  slices `[x y]`, whether x is below y in both dimensions and whether x sees y's fact."
  [kb sub super narrow wide]
  (let [slices {[:sub :narrow]   (slice sub narrow)
                [:sub :wide]     (slice sub wide)
                [:super :narrow] (slice super narrow)
                [:super :wide]   (slice super wide)}
        fact   (into {} (for [k (keys slices)]
                          [k (list (tu/tmp-pred (str "fact" (name (first k)) (name (second k)))))]))
        below? (fn [[m t] [m2 t2]] (and (or (= m m2) (= [m m2] [:sub :super]))
                                        (or (= t t2) (= [t t2] [:narrow :wide]))))]
    (doseq [[k ctx] slices] (v/assert kb (fact k) ctx))
    (for [x (keys slices) y (keys slices) :when (not= x y)]
      [x y (below? x y) (boolean (v/ask? kb (fact y) (slices x)))])))

(tu/deftest-kb genlcx-between-slices-is-genlmonad-times-time-containment
  ;; The product rule, over the four slices two monads and two times make.  A slice sees
  ;; another exactly when both its monad and its time are at or below the other's, so of
  ;; the twelve ordered pairs of distinct slices three see and nine do not.  The two
  ;; diagonal pairs are the ones a one-dimensional ordering gets wrong: (sub, 2000) and
  ;; (super, January) each narrow one dimension and widen the other.
  (declare-cxtimefn! kb)
  (tu/with-terms [CxSuper CxSub]
    (monads! kb CxSuper CxSub)
    (v/assert kb (list 'genlCx CxSub CxSuper) U)
    (let [slices {[:sub :jan]    (slice CxSub '(MonthFn 2000 1))
                  [:sub :year]   (slice CxSub '(YearFn 2000))
                  [:super :jan]  (slice CxSuper '(MonthFn 2000 1))
                  [:super :year] (slice CxSuper '(YearFn 2000))}
          fact   (into {} (for [k (keys slices)]
                            [k (list (tu/tmp-pred (str "fact" (name (first k)) (name (second k)))))]))
          below? (fn [[m t] [m2 t2]] (and (or (= m m2) (= [m m2] [:sub :super]))
                                          (or (= t t2) (= [t t2] [:jan :year]))))]
      (doseq [[k ctx] slices] (v/assert kb (fact k) ctx))
      (doseq [x (keys slices) y (keys slices) :when (not= x y)]
        (testing (str x " sees " y "'s fact exactly when it is below it in both dimensions")
          (is (= (below? x y) (boolean (v/ask? kb (fact y) (slices x))))))))))

(tu/deftest-kb genlcx-between-slices-over-named-times-is-genlmonad-times-time-containment
  ;; The reified twin of genlcx-between-slices-is-genlmonad-times-time-containment: the
  ;; month and the year are named intervals with a stated subintervalOf.
  (declare-cxtimefn! kb)
  (tu/with-terms [CxSuper CxSub Y2000 Jan2000]
    (monads! kb CxSuper CxSub)
    (v/assert kb (list 'genlCx CxSub CxSuper) U)
    (times! kb [Y2000 Jan2000] [] ['starts Jan2000 Y2000] ['subintervalOf Jan2000 Y2000])
    (doseq [[x y below? sees?] (product-pairs kb CxSub CxSuper Jan2000 Y2000)]
      (testing (str x " sees " y "'s fact exactly when it is below it in both dimensions")
        (is (= below? sees?))))))

(tu/deftest-kb genlcx-between-slices-over-a-year-and-an-instant-in-it-is-genlmonad-times-time-containment
  ;; The point twin of genlcx-between-slices-is-genlmonad-times-time-containment: a moment
  ;; of 2000 in place of January, so the time half of the product is subtimeOf rather
  ;; than subintervalOf.
  (declare-cxtimefn! kb)
  (tu/with-terms [CxSuper CxSub]
    (monads! kb CxSuper CxSub)
    (v/assert kb (list 'genlCx CxSub CxSuper) U)
    (doseq [[x y below? sees?] (product-pairs kb CxSub CxSuper '(InstantFn 2000 1 15 12 0 0) '(YearFn 2000))]
      (testing (str x " sees " y "'s fact exactly when it is below it in both dimensions")
        (is (= below? sees?))))))

(tu/deftest-kb genlcx-between-slices-is-the-monads-genlcx-times-time-containment
  ;; The genlCx twin of genlcx-between-slices-is-genlmonad-times-time-containment: the two
  ;; monads are ordered by a stated genlCx.
  (declare-cxtimefn! kb)
  (tu/with-terms [CxSuper CxSub]
    (monads! kb CxSuper CxSub)
    (v/assert kb (list 'genlCx CxSub CxSuper) U)
    (doseq [[x y below? sees?] (product-pairs kb CxSub CxSuper '(MonthFn 2000 1) '(YearFn 2000))]
      (testing (str x " sees " y "'s fact exactly when it is below it in both dimensions")
        (is (= below? sees?))))))

(tu/deftest-kb sibling-sub-monads-each-see-their-super-monad-and-not-each-other
  ;; Twin of sibling-month-slices-do-not-see-each-other.
  ;; slices-along-two-monads-do-not-see-each-other has no common super-monad.
  (declare-cxtimefn! kb)
  (tu/with-terms [p q r CxSuper CxNorth CxSouth]
    (monads! kb CxSuper CxNorth CxSouth)
    (v/assert kb (list 'genlCx CxNorth CxSuper) U)
    (v/assert kb (list 'genlCx CxSouth CxSuper) U)
    (let [sup   (slice CxSuper '(YearFn 2000))
          north (slice CxNorth '(YearFn 2000))
          south (slice CxSouth '(YearFn 2000))]
      (v/assert kb (list r) sup)
      (v/assert kb (list p) north)
      (v/assert kb (list q) south)
      (testing "each sub-monad's slice sees the super-monad's"
        (is (true? (v/ask? kb (list r) north)))
        (is (true? (v/ask? kb (list r) south))))
      (testing "and neither sees the other's facts"
        (is (not (v/ask? kb (list p) south)))
        (is (not (v/ask? kb (list q) north)))))))

(tu/deftest-kb sibling-monads-placed-by-genlcx-each-see-their-super-monad-and-not-each-other
  ;; The genlCx twin of sibling-sub-monads-each-see-their-super-monad-and-not-each-other.
  (declare-cxtimefn! kb)
  (tu/with-terms [p q r CxSuper CxNorth CxSouth]
    (monads! kb CxSuper CxNorth CxSouth)
    (v/assert kb (list 'genlCx CxNorth CxSuper) U)
    (v/assert kb (list 'genlCx CxSouth CxSuper) U)
    (let [sup   (slice CxSuper '(YearFn 2000))
          north (slice CxNorth '(YearFn 2000))
          south (slice CxSouth '(YearFn 2000))]
      (v/assert kb (list r) sup)
      (v/assert kb (list p) north)
      (v/assert kb (list q) south)
      (testing "each sub-monad's slice sees the super-monad's"
        (is (true? (v/ask? kb (list r) north)))
        (is (true? (v/ask? kb (list r) south))))
      (testing "and neither sees the other's facts"
        (is (not (v/ask? kb (list p) south)))
        (is (not (v/ask? kb (list q) north)))))))

(tu/deftest-kb a-monad-below-two-monads-sees-both-at-the-same-time
  ;; Twin of partially-overlapping-slices-and-their-intersection: the intersection
  ;; of two monads is a monad genlMonad-below both.
  (declare-cxtimefn! kb)
  (tu/with-terms [p q r CxLeft CxRight CxBoth]
    (monads! kb CxLeft CxRight CxBoth)
    (v/assert kb (list 'genlCx CxBoth CxLeft) U)
    (v/assert kb (list 'genlCx CxBoth CxRight) U)
    (let [left  (slice CxLeft '(YearFn 2000))
          right (slice CxRight '(YearFn 2000))
          both  (slice CxBoth '(YearFn 2000))]
      (v/assert kb (list p) left)
      (v/assert kb (list q) right)
      (v/assert kb (list r) both)
      (testing "the slice along the monad below both sees both"
        (is (true? (v/ask? kb (list p) both)))
        (is (true? (v/ask? kb (list q) both))))
      (testing "neither of the other two sees the other's fact or the intersection's"
        (is (not (v/ask? kb (list q) left)))
        (is (not (v/ask? kb (list p) right)))
        (is (not (v/ask? kb (list r) left)))
        (is (not (v/ask? kb (list r) right)))))))

(tu/deftest-kb a-monad-genlcx-below-two-monads-sees-both-at-the-same-time
  ;; The genlCx twin of a-monad-below-two-monads-sees-both-at-the-same-time.
  (declare-cxtimefn! kb)
  (tu/with-terms [p q r CxLeft CxRight CxBoth]
    (monads! kb CxLeft CxRight CxBoth)
    (v/assert kb (list 'genlCx CxBoth CxLeft) U)
    (v/assert kb (list 'genlCx CxBoth CxRight) U)
    (let [left  (slice CxLeft '(YearFn 2000))
          right (slice CxRight '(YearFn 2000))
          both  (slice CxBoth '(YearFn 2000))]
      (v/assert kb (list p) left)
      (v/assert kb (list q) right)
      (v/assert kb (list r) both)
      (testing "the slice along the monad below both sees both"
        (is (true? (v/ask? kb (list p) both)))
        (is (true? (v/ask? kb (list q) both))))
      (testing "neither of the other two sees the other's fact or the intersection's"
        (is (not (v/ask? kb (list q) left)))
        (is (not (v/ask? kb (list p) right)))
        (is (not (v/ask? kb (list r) left)))
        (is (not (v/ask? kb (list r) right)))))))

(tu/deftest-kb genlmonad-between-two-monad-contexts-is-their-genlcx
  ;; A monad context's time is unbounded, so between two of them the time half of the
  ;; product always holds and genlCx and genlMonad coincide.  genlMonad is not_assertible,
  ;; so genlCx is the relation stated and genlMonad the one asked.
  (tu/with-terms [p CxSuper CxSub CxA CxB]
    (monads! kb CxSuper CxSub CxA CxB)
    (testing "a stated genlMonad is refused"
      (is (= :not-well-formed (refusal-type #(v/assert kb (list 'genlMonad CxSub CxSuper) U)))))
    (v/assert kb (list 'genlCx CxSub CxSuper) U)
    (v/assert kb (list p) CxSuper)
    (testing "a stated genlCx makes the sub-monad see the super-monad"
      (is (true? (v/sees? kb CxSub CxSuper)))
      (is (true? (v/ask? kb (list p) CxSub))))
    (v/assert kb (list 'genlCx CxA CxB) U)
    (testing "a stated genlCx between two monad contexts is a genlMonad"
      (is (true? (v/ask? kb (list 'genlMonad CxA CxB) U))))))

(tu/deftest-kb subintervalof-between-the-times-of-two-slices-along-one-monad-is-their-genlcx
  ;; The time-dimension twin of genlmonad-between-two-monad-contexts-is-their-genlcx.  Along
  ;; one monad the monad half of the product always holds, so genlCx between two slices
  ;; and subintervalOf between their times coincide, each way: the computed edge, and
  ;; SliceOrderProver reading a stated genlCx back as a subintervalOf between the times.
  (declare-cxtimefn! kb)
  (tu/with-terms [p Wide Narrow A B]
    (times! kb [Wide Narrow A B] [] ['subintervalOf Narrow Wide])
    (let [kw (cx-of kb (v/assert kb (list p) (slice Wide)))]
      (tu/with-terms [q]
        (let [kn (cx-of kb (v/assert kb (list q) (slice Narrow)))]
          (testing "control: a stated subintervalOf makes the narrower slice see the wider"
            (is (true? (v/sees? kb kn kw)))
            (is (true? (v/ask? kb (list p) (slice Narrow))))))))
    (tu/with-terms [r s]
      (let [ka (cx-of kb (v/assert kb (list r) (slice A)))
            kb' (cx-of kb (v/assert kb (list s) (slice B)))]
        (v/assert kb (list 'genlCx ka kb') U)
        (testing "a stated genlCx between two slices along one monad is a subintervalOf between their times"
          (is (true? (v/ask? kb (list 'subintervalOf A B) U))))))))

(tu/deftest-kb a-moments-slice-under-an-intervals-slice-answers-subtimeof-and-not-subintervalof
  (declare-cxtimefn! kb)
  (tu/with-terms [p q I M]
    (times! kb [I] [M])
    (let [ki (cx-of kb (v/assert kb (list p) (slice I)))
          km (cx-of kb (v/assert kb (list q) (slice M)))]
      (v/assert kb (list 'genlCx km ki) U)
      (is (true? (v/ask? kb (list 'subtimeOf M I) U)))
      (is (not (v/ask? kb (list 'subintervalOf M I) U)))
      (testing "an open side answers the times of the slices the other side's slice is ordered against"
        (is (some #{{'?x M}} (v/ask kb (list 'subtimeOf '?x I) U)))
        (is (some #{{'?y I}} (v/ask kb (list 'subtimeOf M '?y) U)))))))

(tu/deftest-kb cxtimeof-and-cxmonadof-take-a-slice-apart
  ;; cxTimeOf answers the slice's time and cxMonadOf its monad; the slice is rebuilt from cxMonadOf and the map time.
  (declare-cxtimefn! kb)
  (tu/with-terms [p CxStory]
    (monads! kb CxStory)
    (let [k (cx-of kb (v/assert kb (list p) (slice CxStory '(YearFn 2000))))]
      (testing "cxTimeOf answers the slice's time and cxMonadOf its monad"
        (is (= [{'?t '(YearFn 2000)}] (v/ask kb (list 'cxTimeOf k '?t) U)))
        (is (= [{'?m CxStory}] (v/ask kb (list 'cxMonadOf k '?m) U))))
      (testing "and the slice rebuilt from its monad and its time is the same context"
        (is (true? (v/ask? kb (list p) (list 'CxTimeFn (list 'CxMonadOfFn k) '(YearFn 2000)))))))))

(tu/deftest-kb a-context-that-states-no-time-is-its-own-monad-and-its-time-is-unknown
  ;; A context with no CxTimeFn map and no stated time is its own monad.  Its time is
  ;; unknown, not Forever.
  (tu/with-entailing
    (tu/with-terms [CxStory]
      (monads! kb CxStory)
      (testing "its monad is itself"
        (is (= [{'?m CxStory}] (v/ask kb (list 'cxMonadOf CxStory '?m) U))))
      (testing "its time is unknown"
        (is (empty? (v/ask kb (list 'cxTimeOf CxStory '?t) U)))
        (is (not (v/ask? kb (list 'cxTimeOf CxStory 'Forever) U))))
      (testing "and Forever contains the year 1 and the year 9000"
        (is (true? (v/ask? kb (list 'subintervalOf '(YearFn 1) 'Forever) U)))
        (is (true? (v/ask? kb (list 'subintervalOf '(YearFn 9000) 'Forever) U)))))))

(tu/deftest-kb a-context-that-states-no-time-is-its-own-monad-and-forever-contains-named-intervals
  ;; The reified twin of a-context-that-states-no-time-is-its-own-monad-and-its-time-is-unknown:
  ;; the years 1 and 9000 become two named intervals, the first stated before the second.
  (tu/with-entailing
    (tu/with-terms [CxStory Early Late]
      (monads! kb CxStory)
      (times! kb [Early Late] [] ['before Early Late])
      (testing "its monad is itself"
        (is (= [{'?m CxStory}] (v/ask kb (list 'cxMonadOf CxStory '?m) U))))
      (testing "its time is unknown, and Forever contains both named intervals"
        (is (empty? (v/ask kb (list 'cxTimeOf CxStory '?t) U)))
        (is (true? (v/ask? kb (list 'subintervalOf Early 'Forever) U)))
        (is (true? (v/ask? kb (list 'subintervalOf Late 'Forever) U)))))))

(tu/deftest-kb a-context-that-states-no-time-is-its-own-monad-and-forever-includes-every-instant
  ;; The point twin of a-context-that-states-no-time-is-its-own-monad-and-its-time-is-unknown:
  ;; the first moment of the year 1 and a moment of the year 9000 in place of the two years.
  (tu/with-entailing
    (tu/with-terms [CxStory]
      (monads! kb CxStory)
      (testing "its monad is itself"
        (is (= [{'?m CxStory}] (v/ask kb (list 'cxMonadOf CxStory '?m) U))))
      (testing "its time is unknown, and Forever includes every instant"
        (is (empty? (v/ask kb (list 'cxTimeOf CxStory '?t) U)))
        (is (true? (v/ask? kb (list 'includesInstant 'Forever '(InstantFn 1 1 1 0 0 0)) U)))
        (is (true? (v/ask? kb (list 'includesInstant 'Forever '(InstantFn 9000 6 1 12 0 0)) U)))))))

(tu/deftest-kb a-slice-is-not-its-own-monad
  (declare-cxtimefn! kb)
  (tu/with-terms [p CxStory]
    (v/assert kb (list 'context CxStory) U)
    (let [s (cx-of kb (v/assert kb (list p) (slice CxStory '(YearFn 2000))))]
      (is (= [{'?m CxStory}] (v/ask kb (list 'cxMonadOf CxStory '?m) U))
          "a context that is not a slice")
      (is (= [{'?m CxStory}] (v/ask kb (list 'cxMonadOf s '?m) U)) "a slice")
      (is (not (v/ask? kb (list 'monad_context s) U)) "monad_context is retired"))))

(tu/deftest-kb a-time-slice-is-temporal-and-a-context-is-neither
  (testing "timeOf is functional at position 2 through the TimeOfFn correspondence"
    (is (true? (v/ask? kb '(functionCorrespondingBinaryPredicate TimeOfFn timeOf) U)))
    (is (true? (v/ask? kb '(functionalInArg timeOf 2) U))))
  (testing "a time slice is temporal"
    (is (true? (v/ask? kb '(genl time_slice_context temporal) U)))
    (is (true? (v/ask? kb '(disjoint temporal atemporal) U))))
  (testing "context itself is neither temporal nor atemporal"
    (is (not (v/ask? kb '(genl context temporal) U)))
    (is (not (v/ask? kb '(genl context atemporal) U))))
  (testing "monad_context is retired"
    (is (not (v/ask? kb '(genl monad_context context) U)))))

(tu/deftest-kb a-constant-context-states-its-cxtimeof-and-a-bounded-time-makes-it-a-slice
  (tu/with-terms [CxStory]
    (v/assert kb (list 'context CxStory) U)
    (v/assert kb (list 'cxTimeOf CxStory '(YearFn 2000)) U M)
    (testing "cxTimeOf answers the stated time"
      (is (true? (v/ask? kb (list 'cxTimeOf CxStory '(YearFn 2000)) U)))
      (is (= [{'?t '(YearFn 2000)}] (v/ask kb (list 'cxTimeOf CxStory '?t) U))))
    (testing "a stated non-Forever time makes the context a time_slice_context"
      (is (true? (v/ask? kb (list 'time_slice_context CxStory) U))))
    (testing "retracting the stated time returns the context to an unknown time"
      (v/retract! kb (v/handle-of kb (list 'cxTimeOf CxStory '(YearFn 2000)) U))
      (is (not (v/ask? kb (list 'time_slice_context CxStory) U)))
      (is (empty? (v/ask kb (list 'cxTimeOf CxStory '?t) U))))))

(tu/deftest-kb a-context-with-a-stated-forever-cxtimeof-is-not-a-time-slice
  (tu/with-terms [CxStory]
    (v/assert kb (list 'context CxStory) U)
    (v/assert kb (list 'cxTimeOf CxStory 'Forever) U M)
    (is (not (v/ask? kb (list 'time_slice_context CxStory) U))
        "Forever is no bounded time")
    (is (= [{'?t 'Forever}] (v/ask kb (list 'cxTimeOf CxStory '?t) U)))))

(tu/deftest-kb a-named-context-with-a-stated-bounded-time-is-a-time-slice
  (doseq [order [:time-first :context-first]]
    (tu/with-terms [CxStory LifeOfStory]
      (v/assert kb (list 'time_interval LifeOfStory) U M)
      (doseq [time ['(YearFn 2000) LifeOfStory]]
        (let [context-fact #(v/assert kb (list 'context CxStory) U)
              time-fact    #(v/assert kb (list 'cxTimeOf CxStory time) U M)]
          (if (= order :time-first)
            (do (time-fact) (context-fact))
            (do (context-fact) (time-fact)))
          (testing (str order " " time)
            (is (true? (v/ask? kb (list 'time_slice_context CxStory) U)))
            (testing "retracting the time withdraws the classification"
              (v/retract! kb (v/handle-of kb (list 'cxTimeOf CxStory time) U))
              (is (not (v/ask? kb (list 'time_slice_context CxStory) U)))
              (is (empty? (v/ask kb (list 'cxTimeOf CxStory '?t) U))))))))))

(tu/deftest-kb a-named-context-time-merges-with-a-written-cxtimeofn-in-every-arrival-order
  ;; The correspondence merge carries a plain symbol, so a named time reaches the written application's constant in either order.
  (doseq [order [:application-first :value-first]]
    (tu/with-terms [parentOf Ann CxStory LifeOfStory]
      (v/assert kb (list 'context CxStory) U)
      (v/assert kb (list 'time_interval LifeOfStory) U M)
      (let [application #(v/assert kb (list parentOf Ann (list 'CxTimeOfFn CxStory)) U)
            value       #(v/assert kb (list 'cxTimeOf CxStory LifeOfStory) U M)]
        (if (= order :application-first)
          (do (application) (value))
          (do (value) (application)))
        (testing (str order)
          (testing "the use answers by the application and by the value"
            (is (true? (v/ask? kb (list parentOf Ann (list 'CxTimeOfFn CxStory)) U)))
            (is (true? (v/ask? kb (list parentOf Ann LifeOfStory) U))))
          (testing "cxTimeOf answers the stated time"
            (is (= [{'?t LifeOfStory}] (v/ask kb (list 'cxTimeOf CxStory '?t) U)))))))))

(tu/deftest-kb a-calendar-context-time-keeps-the-minted-constant-in-every-arrival-order
  ;; The merge carries plain symbols only (`chain/value-entries`, `res/values-of`), so a calendar time stays structural and the application keeps its minted constant.
  (doseq [order [:application-first :value-first]]
    (tu/with-terms [parentOf Ann CxStory]
      (v/assert kb (list 'context CxStory) U)
      (v/assert kb (list 'time_interval '(YearFn 2000)) U M)
      (let [h (if (= order :application-first)
                (let [h (v/assert kb (list parentOf Ann (list 'CxTimeOfFn CxStory)) U)]
                  (v/assert kb (list 'cxTimeOf CxStory '(YearFn 2000)) U M)
                  h)
                (do (v/assert kb (list 'cxTimeOf CxStory '(YearFn 2000)) U M)
                    (v/assert kb (list parentOf Ann (list 'CxTimeOfFn CxStory)) U)))]
        (testing (str order)
          (testing "the write keeps the application's minted constant"
            (is (nat-read/reified-object-symbol? (nth (:sentence (v/sentex kb h)) 2)))
            (is (not= (list parentOf Ann '(YearFn 2000)) (:sentence (v/sentex kb h)))))
          (testing "a query by the application answers and a query by the value does not"
            (is (true? (v/ask? kb (list parentOf Ann (list 'CxTimeOfFn CxStory)) U)))
            (is (not (v/ask? kb (list parentOf Ann '(YearFn 2000)) U))))
          (testing "cxTimeOf answers the calendar time"
            (is (= [{'?t '(YearFn 2000)}] (v/ask kb (list 'cxTimeOf CxStory '?t) U)))))))))

(tu/deftest-kb a-cxtimefn-slice-answers-its-map-time-and-a-differing-stated-cxtimeof-beside-it
  (declare-cxtimefn! kb)
  (tu/with-terms [p CxStory]
    (monads! kb CxStory)
    (let [k (cx-of kb (v/assert kb (list p) (slice CxStory '(YearFn 2000))))]
      (testing "a slice with no stated time answers the time in its natFormula map"
        (is (= [{'?t '(YearFn 2000)}] (v/ask kb (list 'cxTimeOf k '?t) U))))
      (testing "a stated time that differs is answered beside the map time"
        (v/assert kb (list 'cxTimeOf k '(YearFn 2001)) U M)
        (is (= #{{'?t '(YearFn 2000)} {'?t '(YearFn 2001)}}
               (set (v/ask kb (list 'cxTimeOf k '?t) U))))))))

(tu/deftest-kb forever-contains-every-time-interval-and-includes-every-time-point
  (tu/with-terms [Early Noon]
    (times! kb [Early] [Noon])
    (is (true? (v/ask? kb (list 'subintervalOf Early 'Forever) U)))
    (is (true? (v/ask? kb (list 'includesInstant 'Forever Noon) U)))
    (is (not (v/ask? kb (list 'subintervalOf Noon 'Forever) U)) "a time point is no interval")
    (testing "an open goal binds each time interval"
      (is (contains? (set (map #(get % '?i) (v/ask kb '(subintervalOf ?i Forever) U))) Early)))))

(tu/deftest-kb a-slice-of-a-slice-in-cxtimefns-first-argument-is-the-slice-at-the-intersection
  ;; Issue #181: CxTimeFn's first argument is any context, so a write into a slice of a
  ;; slice is stored, and the slice of a slice is the slice of the inner slice's monad at
  ;; the intersection of the two times, by time.txt's contextArgFold declaration.
  (declare-cxtimefn! kb)
  (tu/with-terms [p q r CxStory]
    (monads! kb CxStory)
    (testing "control: a write into a slice along a monad context is stored"
      (is (= :answered (refusal-type #(v/assert kb (list p) (slice CxStory '(YearFn 2000)))))))
    (testing "a slice's monad is the context it slices"
      (is (= [{'?m CxStory}]
             (v/ask kb (list 'cxMonadOf
                             (cx-of kb (v/assert kb (list r) (slice CxStory '(YearFn 2001))))
                             '?m)
                    U))))
    (testing "a write into a slice of a slice spelled with CxTimeFn twice lands in the slice at the intersection"
      (is (= (cx-of kb (v/assert kb (list q) (slice (slice CxStory '(YearFn 2000)) '(MonthFn 2000 1))))
             (cx-of kb (v/assert kb (list q) (slice CxStory '(TimeIntersectionFn (YearFn 2000)
                                                                                 (MonthFn 2000 1))))))))))

(tu/deftest-kb cxtimefns-second-argument-is-typed-a-time
  ;; The time-dimension twin of a-slice-of-a-slice-in-cxtimefns-first-argument-is-the-slice-at-the-intersection:
  ;; CxTimeFn's second argument is a time, so a write into a slice keyed by a context or by a
  ;; number is refused for its argument type; `(context CxStory)` is stated for the check.
  (declare-cxtimefn! kb)
  (tu/with-terms [p q CxStory]
    (monads! kb CxStory)
    (v/assert kb (list 'context CxStory) U)
    (testing "control: a write into a slice keyed by a time is stored"
      (is (= :answered (refusal-type #(v/assert kb (list p) (slice CxStory '(YearFn 2000)))))))
    (testing "a write into a slice keyed by a context is refused for its argument type"
      (is (= :arg-type (refusal-type #(v/assert kb (list q) (slice CxStory CxStory))))))
    (testing "and so is a write into a slice keyed by a number"
      (is (= :arg-type (refusal-type #(v/assert kb (list q) (slice CxStory 2000))))))))

(tu/deftest-kb a-slice-of-a-slice-is-the-slice-of-its-monad-at-the-narrower-time
  ;; Issue #181 defines a slice of a slice through the two parts: January of the slice
  ;; (CxStory, 2000) is (CxTimeFn (CxMonadOfFn S) (MonthFn 2000 1)), which is the slice
  ;; (CxStory, January 2000), and it sees what S holds.
  (declare-cxtimefn! kb)
  (tu/with-terms [p q CxStory]
    (monads! kb CxStory)
    (let [s  (cx-of kb (v/assert kb (list p) (slice CxStory '(YearFn 2000))))
          ss (list 'CxTimeFn (list 'CxMonadOfFn s) '(MonthFn 2000 1))]
      (testing "a write into the slice of S at January lands in (CxStory, January 2000)"
        (is (= (cx-of kb (v/assert kb (list q) ss))
               (cx-of kb (v/assert kb (list q) (slice CxStory '(MonthFn 2000 1)))))))
      (testing "and that slice sees S's fact"
        (is (true? (v/ask? kb (list p) ss)))))))

(tu/deftest-kb a-slice-of-a-slice-at-a-named-narrower-time-is-the-slice-of-its-monad-there
  ;; The reified twin of a-slice-of-a-slice-is-the-slice-of-its-monad-at-the-narrower-time:
  ;; the year and the month are named intervals with a stated subintervalOf.
  (declare-cxtimefn! kb)
  (tu/with-terms [p q CxStory Y2000 Jan2000]
    (monads! kb CxStory)
    (times! kb [Y2000 Jan2000] [] ['starts Jan2000 Y2000] ['subintervalOf Jan2000 Y2000])
    (let [s  (cx-of kb (v/assert kb (list p) (slice CxStory Y2000)))
          ss (list 'CxTimeFn (list 'CxMonadOfFn s) Jan2000)]
      (testing "a write into the slice of S at the named January lands in (CxStory, January)"
        (is (= (cx-of kb (v/assert kb (list q) ss))
               (cx-of kb (v/assert kb (list q) (slice CxStory Jan2000))))))
      (testing "and that slice sees S's fact"
        (is (true? (v/ask? kb (list p) ss)))))))

(tu/deftest-kb a-slice-of-a-slice-at-an-instant-is-the-slice-of-its-monad-at-that-instant
  ;; The point twin of a-slice-of-a-slice-is-the-slice-of-its-monad-at-the-narrower-time:
  ;; the slice of S at a moment of 2000, in place of its January.
  (declare-cxtimefn! kb)
  (tu/with-terms [p q CxStory]
    (monads! kb CxStory)
    (let [noon '(InstantFn 2000 6 1 12 0 0)
          s    (cx-of kb (v/assert kb (list p) (slice CxStory '(YearFn 2000))))
          ss   (list 'CxTimeFn (list 'CxMonadOfFn s) noon)]
      (testing "a write into the slice of S at the moment lands in (CxStory, that moment)"
        (is (= (cx-of kb (v/assert kb (list q) ss))
               (cx-of kb (v/assert kb (list q) (slice CxStory noon))))))
      (testing "and that slice sees S's fact"
        (is (true? (v/ask? kb (list p) ss)))))))

(tu/deftest-kb a-slice-of-a-slice-along-the-monad-axis-is-the-slice-of-a-sub-monad-at-its-time
  ;; The monad-dimension twin of a-slice-of-a-slice-is-the-slice-of-its-monad-at-the-narrower-time:
  ;; (CxTimeFn CxSubStory (YearFn 2000)) is the slice (CxSubStory, 2000), for S the slice (CxStory, 2000) and CxSubStory genlMonad-below CxStory.
  (declare-cxtimefn! kb)
  (tu/with-terms [p q CxStory CxSubStory]
    (monads! kb CxStory CxSubStory)
    (v/assert kb (list 'genlCx CxSubStory CxStory) U)
    (v/assert kb (list p) (slice CxStory '(YearFn 2000)))
    (let [ss (list 'CxTimeFn CxSubStory '(YearFn 2000))]
      (testing "a write into the sub-monad's slice at S's time lands in (CxSubStory, 2000)"
        (is (= (cx-of kb (v/assert kb (list q) ss))
               (cx-of kb (v/assert kb (list q) (slice CxSubStory '(YearFn 2000)))))))
      (testing "and that slice sees S's fact"
        (is (true? (v/ask? kb (list p) ss)))))))

;; A slice of a slice is defined through its two parts: `cxMonadOf` of a slice is the monad
;; of the context it slices, and `cxTimeOf` the `TimeIntersectionFn` of that context's time
;; and its own. The tests below write the inner slice as its `cx/` constant; the spelling with
;; `CxTimeFn` twice names a different constant until the engine equates the two
;; (a-slice-of-a-slice-spelled-with-cxtimefn-twice-is-the-slice-at-the-intersection). They state
;; `(context CxStory)`, which `(genlCx CxStory CxWell)` entails only under the entailing reading.

(def ^:private slice-query
  "The depth the TimeIntersectionFn rules need."
  {:max-depth 6})

(tu/deftest-kb a-slice-of-a-slice-has-the-monad-of-the-context-it-slices
  (declare-cxtimefn! kb)
  (tu/with-terms [p q r CxStory]
    (monads! kb CxStory)
    (v/assert kb (list 'context CxStory) U)
    (let [s   (cx-of kb (v/assert kb (list p) (slice CxStory '(YearFn 2000))))
          ss  (cx-of kb (v/assert kb (list q) (slice s '(MonthFn 2000 1))))
          sss (cx-of kb (v/assert kb (list r) (slice ss '(DayFn 2000 1 15))))]
      (testing "a context that is not a slice is its own monad"
        (is (= [{'?m CxStory}] (v/query kb (list 'cxMonadOf CxStory '?m) U slice-query))))
      (testing "a slice, a slice of it and a slice of that all have its monad"
        (doseq [k [s ss sss]]
          (is (= [{'?m CxStory}] (v/query kb (list 'cxMonadOf k '?m) U slice-query))))))))

(tu/deftest-kb the-intersection-of-two-intervals-is-inside-each
  ;; Named intervals, so the rules that put an intersection inside each argument read a
  ;; believed time_interval for both.
  (tu/with-terms [JanJun AprSep]
    (times! kb [JanJun AprSep] [] ['overlaps JanJun AprSep])
    (let [both (list 'TimeIntersectionFn JanJun AprSep)]
      (is (true? (v/query? kb (list 'subintervalOf both JanJun) U slice-query)))
      (is (true? (v/query? kb (list 'subintervalOf both AprSep) U slice-query))))))

(tu/deftest-kb a-slice-of-a-slice-covers-the-intersection-of-the-two-times
  (declare-cxtimefn! kb)
  (tu/with-terms [p q CxStory Y2000 Jan2000]
    (monads! kb CxStory)
    (v/assert kb (list 'context CxStory) U)
    (times! kb [Y2000 Jan2000] [])
    (let [s  (cx-of kb (v/assert kb (list p) (slice CxStory Y2000)))
          ss (cx-of kb (v/assert kb (list q) (slice s Jan2000)))
          both (apply list 'TimeIntersectionFn (sort-by str [Y2000 Jan2000]))]
      (testing "a slice of a monad covers its own time"
        (is (= [{'?t Y2000}] (v/query kb (list 'cxTimeOf s '?t) U slice-query))))
      (testing "a slice of that slice covers the intersection of the two times"
        (is (= [{'?t both}] (v/query kb (list 'cxTimeOf ss '?t) U slice-query)))))))

(tu/deftest-kb a-slice-at-an-intersection-sees-the-slice-at-each-of-the-two-times
  ;; contextArgSubrelation CxTimeFn 2 subintervalOf orders the intersection's slice under the
  ;; slice at each argument: TimeIntersectionFn is the meet over subtimeOf, so the order over
  ;; time points links the intersection's start and end inside each argument's.
  (declare-cxtimefn! kb)
  (tu/with-terms [p q r CxStory JanJun AprSep]
    (monads! kb CxStory)
    (times! kb [JanJun AprSep] [] ['overlaps JanJun AprSep])
    (let [both (slice CxStory (list 'TimeIntersectionFn JanJun AprSep))]
      (v/assert kb (list p) (slice CxStory JanJun))
      (v/assert kb (list q) (slice CxStory AprSep))
      (v/assert kb (list r) both)
      (testing "the slice at the intersection sees both"
        (is (true? (v/query? kb (list p) both slice-query)))
        (is (true? (v/query? kb (list q) both slice-query))))
      (testing "and neither slice sees the intersection's fact"
        (is (not (v/ask? kb (list r) (slice CxStory JanJun))))
        (is (not (v/ask? kb (list r) (slice CxStory AprSep))))))))

(tu/deftest-kb a-slice-of-a-slice-spelled-with-cxtimefn-twice-is-the-slice-at-the-intersection
  ;; time.txt's contextArgFold declaration: (CxTimeFn (CxTimeFn M A) B) and (CxTimeFn M
  ;; (TimeIntersectionFn A B)) name one context, so a write through either lands in the
  ;; same cx/ constant, and the twice-spelled slice has M's monad.
  (declare-cxtimefn! kb)
  (tu/with-terms [p q CxStory Y2000 Jan2000]
    (monads! kb CxStory)
    (v/assert kb (list 'context CxStory) U)
    (times! kb [Y2000 Jan2000] [])
    (let [twice (slice (slice CxStory Y2000) Jan2000)
          once  (slice CxStory (list 'TimeIntersectionFn Y2000 Jan2000))]
      (testing "the two spellings reify to one cx/ context"
        (is (= (cx-of kb (v/assert kb (list p) twice))
               (cx-of kb (v/assert kb (list q) once)))))
      (testing "and the twice-spelled slice has CxStory's monad"
        (is (= [{'?m CxStory}]
               (v/query kb (list 'cxMonadOf (cx-of kb (v/assert kb (list p) twice)) '?m)
                        U slice-query)))))))

(tu/deftest-kb an-intersection-is-a-subtime-of-each-argument-whatever-kind-of-time
  ;; TimeIntersectionFn is the meet over subtimeOf, which relates any two times, so the
  ;; intersection of an interval and an instant is a subtime of each.
  (tu/with-terms [Y2000 Noon]
    (times! kb [Y2000] [Noon] ['includesInstant Y2000 Noon])
    (let [both (list 'TimeIntersectionFn Y2000 Noon)]
      (is (true? (v/query? kb (list 'subtimeOf both Y2000) U slice-query)))
      (is (true? (v/query? kb (list 'subtimeOf both Noon) U slice-query))))))

(tu/deftest-kb an-instant-inside-a-time-and-a-subinterval-are-subtimes-of-it
  ;; subtimeOf is one time lying within another, whatever the two kinds of time: an
  ;; instant a time includes, and an interval inside another, are each a subtime of it,
  ;; and a subtime is a part.
  (tu/with-terms [Y2000 Jan2000 Noon]
    (times! kb [Y2000 Jan2000] [Noon] ['includesInstant Y2000 Noon] ['subintervalOf Jan2000 Y2000])
    (testing "an instant the year includes is a subtime of it"
      (is (true? (v/query? kb (list 'subtimeOf Noon Y2000) U slice-query))))
    (testing "a subinterval of the year is a subtime of it, and a part of it"
      (is (true? (v/query? kb (list 'subtimeOf Jan2000 Y2000) U slice-query)))
      (is (true? (v/query? kb (list 'partOf Jan2000 Y2000) U slice-query))))))

(tu/deftest-kb the-intersection-of-a-time-and-an-instant-inside-it-is-the-instant
  ;; The `:monotonic` includesInstant rewrites the meet of the year and the moment to the
  ;; moment, which restates the slice's natFormula map.
  (declare-cxtimefn! kb)
  (tu/with-terms [p q CxStory Y2000 Noon]
    (monads! kb CxStory)
    (v/assert kb (list 'context CxStory) U)
    (times! kb [Y2000] [Noon])
    (stated! kb ['includesInstant Y2000 Noon])
    (let [s  (cx-of kb (v/assert kb (list p) (slice CxStory Y2000)))
          ss (cx-of kb (v/assert kb (list q) (slice s Noon)))]
      (testing "the slice of the year slice at the moment covers the moment"
        (is (= [{'?t Noon}] (v/query kb (list 'cxTimeOf ss '?t) U slice-query)))))))

(tu/deftest-kb a-meet-slices-cxtimeof-reads-the-intersection-in-either-order-of-the-inclusion
  ;; The meet slice's map time is the intersection; the inclusion restates it to the moment, and retracting the inclusion restores it, in either order.
  (declare-cxtimefn! kb)
  (doseq [first? [true false]]
    (tu/with-terms [p q CxStory Y2000 Noon]
      (monads! kb CxStory)
      (v/assert kb (list 'context CxStory) U)
      (times! kb [Y2000] [Noon])
      (let [incl! #(v/assert kb (list 'includesInstant Y2000 Noon) U M)
            ih    (when first? (incl!))
            s     (cx-of kb (v/assert kb (list p) (slice CxStory Y2000)))
            ss    (cx-of kb (v/assert kb (list q) (slice s Noon)))
            ih    (or ih (incl!))
            meet  (list 'TimeIntersectionFn Noon Y2000)
            read  #(set (map (fn [b] (get b '?t)) (v/query kb (list 'cxTimeOf ss '?t) U slice-query)))
            held  (read)]
        (v/retract! kb ih)
        (is (= [#{Noon} #{meet}] [held (read)])
            (str "inclusion " (if first? "first" "last")))))))

(defn- meet-and-moment-reading
  "Whether CxStory's Noon slice sees `(q)`, written through the Noon slice of its year
  slice, and whether that slice sees `(r)`, written through the Noon slice.  The
  `:monotonic` `(includesInstant Y2000 Noon)` is stated `:first` or `:last` relative to
  the writes, which reads `[while-stated retracted]`, or never (`:never`), which reads one."
  [kb inclusion]
  (tu/with-terms [p q r CxStory Y2000 Noon]
    (monads! kb CxStory)
    (v/assert kb (list 'context CxStory) U)
    (times! kb [Y2000] [Noon])
    (let [incl (list 'includesInstant Y2000 Noon)
          _    (when (= :first inclusion) (v/assert kb incl U M))
          s    (cx-of kb (v/assert kb (list p) (slice CxStory Y2000)))
          ss   (cx-of kb (v/assert kb (list q) (slice s Noon)))
          k    (cx-of kb (v/assert kb (list r) (slice CxStory Noon)))
          _    (when (= :last inclusion) (v/assert kb incl U M))
          read #(vector (v/query? kb (list q) k) (v/query? kb (list r) ss))]
      (if (= :never inclusion)
        (read)
        (let [held (read)]
          (v/retract! kb (v/handle-of kb incl U))
          [held (read)])))))

(tu/deftest-kb a-meet-slice-and-the-slice-at-its-absorbing-argument-read-as-one-in-either-order
  ;; The rewrite restates the meet slice's map to the moment slice's expression.
  (declare-cxtimefn! kb)
  (doseq [inclusion [:first :last]]
    (is (= [true true] (first (meet-and-moment-reading kb inclusion)))
        (str "inclusion " (name inclusion)))))

(tu/deftest-kb a-meet-slice-and-the-slice-at-its-absorbing-argument-read-as-never-joined-once-the-inclusion-goes
  (declare-cxtimefn! kb)
  (is (= #{(meet-and-moment-reading kb :never)}
         (into #{} (map #(second (meet-and-moment-reading kb %))) [:first :last]))))

(tu/deftest-kb a-slice-at-an-empty-intersection-is-refused
  ;; January and February 2000 share no time, so a write into the slice at their
  ;; intersection is refused, and so is one into the February slice of the January slice,
  ;; which folds to it.  The control is a slice at the intersection of January and the
  ;; year, which share January.
  (declare-cxtimefn! kb)
  (tu/with-terms [p q CxStory]
    (monads! kb CxStory)
    (let [jan          '(MonthFn 2000 1)
          feb          '(MonthFn 2000 2)
          jan-and-2000 (slice CxStory (list 'TimeIntersectionFn jan '(YearFn 2000)))
          jan-and-feb  (slice CxStory (list 'TimeIntersectionFn jan feb))]
      (testing "control: a write into the slice at the intersection of January and 2000 is stored"
        (is (= :answered (refusal-type #(v/assert kb (list p) jan-and-2000)))))
      (testing "a write into the slice at the intersection of January and February is refused"
        (is (= [:not-well-formed :not-well-formed]
               [(refusal-type #(v/assert kb (list q) jan-and-feb))
                (:type (first (v/check kb (list q) jan-and-feb)))])))
      (testing "a write into the February slice of the January slice is refused"
        (is (= :not-well-formed
               (refusal-type #(v/assert kb (list q) (slice (slice CxStory jan) feb)))))))))

;; =========================================================================
;; The real world's present, and temporal projection
;; =========================================================================
;; The present is a time slice along the real world, `(CxTimeFn CxRealWorld
;; (IntervalAfterFn W))`: every moment at or after the instant W. A fact stated there is
;; true from W on, in the true-when shape of pr_status_true_when_test.clj. W is reached
;; through lower bounds: a clock reading states `(instantNotBefore W T)`, and with no upper
;; bound an exact reading ("it is 3:41") and a dated present-tense fact are not stated in
;; the present slice at all.
;;
;; Projection is CxChange's inertia carried across contexts: a fluent started in one slice
;; still holds at a later moment until something ends it. A plain fact of a past slice is
;; not projected.

(def ^:private W
  "The instant the real world's present starts from."
  'TmpPresentStart)

(def ^:private present
  "The real world's present: the slice of CxRealWorld at or after W."
  (slice 'CxRealWorld (list 'IntervalAfterFn W)))

(defn- present!
  "Make W a time_point, and return the present slice."
  [kb]
  (v/assert kb (list 'time_point W) U)
  present)

(defn- reading!
  "A clock reading: W is no earlier than the InstantFn moment `fields`."
  [kb fields]
  (present! kb)
  (v/assert kb (list 'instantNotBefore W (cons 'InstantFn fields)) U))

(defn- reading-at!
  "A clock reading at a named moment: W is no earlier than `moment`."
  [kb moment]
  (present! kb)
  (v/assert kb (list 'instantNotBefore W moment) U))

(defn- real-slice
  "The slice of the real world at `time`."
  [time]
  (slice 'CxRealWorld time))

(defn- fluent!
  "Declare `state-fn` a fluent constructor and return the fluent `(state-fn thing)`."
  [kb state-fn thing]
  (v/assert kb (list 'result state-fn 'fluent) U)
  (list state-fn thing))

(defn- happened!
  "In `ctx`, state that `event` happened at `instant` and `effect` (initiates or
  terminates) `fluent` there."
  [kb ctx event effect fluent instant]
  (doseq [s [(list 'event event) (list 'happens event instant)
             (list effect event fluent instant)]]
    (v/assert kb s ctx)))

(tu/deftest-kb a-fact-true-in-the-real-worlds-present-is-not-true-timelessly
  ;; Nothing above the present slice sees what it states.  Whether the slice sees the
  ;; real world at large is a-past-slice-of-the-real-world-sees-the-real-world-and-not-what-holds-in-the-present.
  (tu/with-terms [p]
    (v/assert kb (list p) (present! kb))
    (testing "control: the present slice holds it"
      (is (true? (v/ask? kb (list p) present))))
    (testing "a fact true in the present is not true timelessly, in general, or in the real world at large"
      (is (not (v/ask? kb (list p) U)))
      (is (not (v/ask? kb (list p) 'CxWell)))
      (is (not (v/ask? kb (list p) 'CxRealWorld))))))

(tu/deftest-kb the-present-slice-is-the-real-world-from-w-on
  ;; The slice read back through #181's two functions: its monad is CxRealWorld and its
  ;; time is the interval after W, read off the slice's natFormula map.
  (tu/with-terms [p]
    (let [k (cx-of kb (v/assert kb (list p) (present! kb)))]
      (testing "the present slice's monad is CxRealWorld"
        (is (= [{'?m 'CxRealWorld}] (v/query kb (list 'cxMonadOf k '?m) U {:max-depth 4}))))
      (testing "and its time is the interval after W"
        (is (true? (v/query? kb (list 'cxTimeOf k (list 'IntervalAfterFn W)) U {:max-depth 4})))))))

(tu/deftest-kb a-later-clock-reading-supersedes-an-earlier-one
  ;; A reading on Saturday 17 October 2026, then a later one on Sunday the 18th.  Both
  ;; bounds on W stay true, and the tightest known lower bound on W moves from Saturday's
  ;; reading to Sunday's.
  (v/add-reasoner kb :point :calendar :tightest-start-bound)
  (present! kb)
  (reading! kb [2026 10 17 9 0 0])
  (testing "after Saturday's reading: W is no earlier than Saturday, and Sunday is unknown"
    (is (true? (v/ask? kb (list 'instantNotBefore W '(InstantFn 2026 10 17 0 0 0)) U)))
    (is (= :unknown (verdict kb (list 'instantNotBefore W '(InstantFn 2026 10 18 0 0 0)) U)))
    (is (= [{'?t '(InstantFn 2026 10 17 9 0 0)}]
           (v/ask kb (list 'tightestStartBoundOf W '?t) U))))
  (reading! kb [2026 10 18 9 0 0])
  (testing "after Sunday's: W is no earlier than Sunday"
    (is (true? (v/ask? kb (list 'instantNotBefore W '(InstantFn 2026 10 18 0 0 0)) U))))
  (testing "and the tightest known lower bound on W is Sunday's reading, not Saturday's"
    (is (= [{'?t '(InstantFn 2026 10 18 9 0 0)}]
           (v/ask kb (list 'tightestStartBoundOf W '?t) U)))))

(tu/deftest-kb a-later-reading-at-a-named-moment-supersedes-an-earlier-one
  ;; The reified twin of a-later-clock-reading-supersedes-an-earlier-one: the two readings
  ;; and the two midnights are named moments, ordered as the calendar orders the
  ;; original's.  The point prover takes the place of the calendar clock.
  (v/add-reasoner kb :point :tightest-start-bound)
  (tu/with-terms [SatMidnight SatReading SunMidnight SunReading]
    (present! kb)
    (chain! kb SatMidnight SatReading SunMidnight SunReading)
    (reading-at! kb SatReading)
    (testing "after the first reading: W is no earlier than the first midnight, and the second is unknown"
      (is (true? (v/ask? kb (list 'instantNotBefore W SatMidnight) U)))
      (is (= :unknown (verdict kb (list 'instantNotBefore W SunMidnight) U)))
      (is (= [{'?t SatReading}] (v/ask kb (list 'tightestStartBoundOf W '?t) U))))
    (reading-at! kb SunReading)
    (testing "after the second: W is no earlier than the second midnight"
      (is (true? (v/ask? kb (list 'instantNotBefore W SunMidnight) U))))
    (testing "and the tightest known lower bound on W is the second reading, not the first"
      (is (= [{'?t SunReading}] (v/ask kb (list 'tightestStartBoundOf W '?t) U))))))

(tu/deftest-kb with-no-clock-reading-the-present-is-unknown
  ;; With no reading nothing places W, not even after the year 1.
  ;; Correct by design, and passing today; it stays a test so a change that reads the
  ;; host's clock into the KB breaks it.
  (v/add-reasoner kb :point :calendar)
  (present! kb)
  (testing "W is neither known to be after nor before the start of the year 1"
    (is (= :unknown (verdict kb (list 'instantNotBefore W '(InstantFn 1 1 1 0 0 0)) U))))
  (testing "and no earliest W is answered"
    (is (empty? (v/ask kb (list 'earliestStartOf W '?t) U)))))

(tu/deftest-kb with-no-clock-reading-the-present-is-unknown-against-a-named-moment
  ;; The reified twin of with-no-clock-reading-the-present-is-unknown: with no reading,
  ;; nothing places W against a named moment either.  Correct by design.
  (v/add-reasoner kb :point)
  (tu/with-terms [LongAgo]
    (present! kb)
    (times! kb [] [LongAgo])
    (testing "W is neither known to be after nor before the named moment"
      (is (= :unknown (verdict kb (list 'instantNotBefore W LongAgo) U))))
    (testing "and no earliest W is answered"
      (is (empty? (v/ask kb (list 'earliestStartOf W '?t) U))))))

(tu/deftest-kb an-exact-present-and-a-dated-present-tense-fact-are-refused-in-the-present
  ;; The present holds bounds on W, never an exact W and never a dated
  ;; present-tense fact; the day and an age are derived from readings, as bounds.  The
  ;; control is a reading stated in the present slice, which is stored.
  (present! kb)
  (testing "control: a lower-bound reading is stored"
    (is (= :answered (refusal-type #(v/assert kb (list 'instantNotBefore W '(InstantFn 2026 10 21 3 41 0))
                                              present)))))
  (testing "\"it is 3:41\" is refused"
    (is (not= :answered
              (refusal-type #(v/assert kb (list 'instantEqual W '(InstantFn 2026 10 21 3 41 0))
                                       present)))))
  (testing "\"today is Saturday 17 October 2026\" is refused"
    (is (not= :answered
              (refusal-type #(v/assert kb (list 'includesInstant '(DayFn 2026 10 17) W)
                                       present))))))

(tu/deftest-kb an-exact-present-and-a-present-tense-fact-at-named-times-are-refused-in-the-present
  ;; The reified twin of an-exact-present-and-a-dated-present-tense-fact-are-refused-in-the-present:
  ;; the moment and the day are named, so a refusal that reads only the calendar spelling
  ;; misses them.  The control is a reading at a named moment, which is stored.
  (tu/with-terms [ReadAt TwentyOneFortyOne Saturday Onward]
    (present! kb)
    (times! kb [Saturday Onward] [ReadAt TwentyOneFortyOne] ['intervalAfterOf ReadAt Onward])
    (testing "control: a lower-bound reading at a named moment is stored"
      (is (= :answered (refusal-type #(v/assert kb (list 'instantNotBefore W ReadAt) present)))))
    (testing "control: W inside a named time an intervalAfterOf fact gives no end is stored"
      (is (= :answered (refusal-type #(v/assert kb (list 'includesInstant Onward W) present)))))
    (testing "\"it is the named moment\" is refused"
      (is (not= :answered
                (refusal-type #(v/assert kb (list 'instantEqual W TwentyOneFortyOne) present)))))
    (testing "\"today is the named Saturday\" is refused"
      (is (not= :answered
                (refusal-type #(v/assert kb (list 'includesInstant Saturday W) present)))))))

(tu/deftest-kb an-upper-bound-on-the-present-s-start-is-refused-in-the-present
  (tu/with-terms [p CxPresentSpec ReadAt]
    (let [at345 '(InstantFn 2026 10 21 3 45 0)]
      (v/assert kb (list 'genlCx CxPresentSpec (cx-of kb (v/assert kb (list p) (present! kb)))) U)
      (times! kb [] [ReadAt])
      (doseq [ctx [present CxPresentSpec]
              s   [(list 'instantNotBefore W at345) (list 'instantAfter W ReadAt)
                   (list 'instantBefore at345 W)]]
        (testing (str "control: the lower bound " (pr-str s) " is stored in " ctx)
          (is (= :answered (refusal-type #(v/assert kb s ctx))))))
      (doseq [ctx [present CxPresentSpec]
              s   [(list 'instantBefore W at345) (list 'instantNotAfter W ReadAt)
                   (list 'instantAfter at345 W) (list 'instantNotBefore ReadAt W)]]
        (testing (str "the upper bound " (pr-str s) " is refused in " ctx)
          (is (= [:exact-present] (mapv :type (v/check kb s ctx))))
          (is (= :exact-present (tu/refusal-type #(v/assert kb s ctx)))))))))

(tu/deftest-kb a-genlcx-edge-placing-an-upper-bound-on-the-present-under-the-present-is-refused
  (tu/with-terms [p CxBound CxRead]
    (let [k (cx-of kb (v/assert kb (list p) (present! kb)))]
      (v/assert kb (list 'instantBefore W '(InstantFn 2026 10 21 3 45 0)) CxBound)
      (v/assert kb (list 'instantBefore '(InstantFn 2026 10 21 3 41 0) W) CxRead)
      (testing "control: an edge placing a context that holds a lower bound under the present is stored"
        (is (= :answered (refusal-type #(v/assert kb (list 'genlCx CxRead k) U)))))
      (testing "an edge placing a context that holds an upper bound under the present is refused"
        (is (= :exact-present (tu/refusal-type #(v/assert kb (list 'genlCx CxBound k) U))))))))

(tu/deftest-kb a-genlcx-edge-placing-an-exact-present-under-the-present-is-refused
  (tu/with-terms [p CxExact CxRead]
    (let [k     (cx-of kb (v/assert kb (list p) (present! kb)))
          at341 '(InstantFn 2026 10 21 3 41 0)]
      (testing "an exact present in a context the present slice is not above is stored"
        (is (= :answered (refusal-type #(v/assert kb (list 'instantEqual W at341) CxExact)))))
      (v/assert kb (list 'instantNotBefore W at341) CxRead)
      (testing "control: an edge placing a context that holds a reading under the present is stored"
        (is (= :answered (refusal-type #(v/assert kb (list 'genlCx CxRead k) U)))))
      (testing "an edge placing a context that holds an exact present under the present is refused"
        (is (= [:exact-present] (mapv :type (v/check kb (list 'genlCx CxExact k) U))))
        (is (= :exact-present (tu/refusal-type #(v/assert kb (list 'genlCx CxExact k) U))))
        (is (false? (v/sees? kb CxExact k)))))))

(tu/deftest-kb an-exact-present-and-a-dated-present-tense-fact-are-refused-in-a-spec-of-the-present
  ;; The twin of an-exact-present-and-a-dated-present-tense-fact-are-refused-in-the-present
  ;; in a context declared under the present slice.  What W is does not change below the
  ;; present, so the refusals hold there too, and a reading is stored there as it is in
  ;; the present.
  (tu/with-terms [p CxPresentSpec]
    (let [k (cx-of kb (v/assert kb (list p) (present! kb)))]
      (v/assert kb (list 'genlCx CxPresentSpec k) U)
      (testing "control: the spec sees the present, and a lower-bound reading is stored in it"
        (is (true? (v/sees? kb CxPresentSpec k)))
        (is (= :answered
               (refusal-type #(v/assert kb (list 'instantNotBefore W '(InstantFn 2026 10 21 3 41 0))
                                        CxPresentSpec)))))
      (testing "\"it is 3:41\" is refused"
        (is (not= :answered
                  (refusal-type #(v/assert kb (list 'instantEqual W '(InstantFn 2026 10 21 3 41 0))
                                           CxPresentSpec)))))
      (testing "\"today is Saturday 17 October 2026\" is refused"
        (is (not= :answered
                  (refusal-type #(v/assert kb (list 'includesInstant '(DayFn 2026 10 17) W)
                                           CxPresentSpec))))))))

(tu/deftest-kb w-is-derived-after-saturday-from-its-tightest-lower-bound-and-never-as-an-exact-instant
  ;; W read at no earlier than 09:00 on Saturday 17 October 2026.  The tightest known lower
  ;; bound on W is that reading, which falls after the start of Saturday, so W does too.
  ;; Nothing bounds W from above, so no instant is derived equal to W; W's six own points
  ;; equal it, minted `(time_point W)`.  A reading on 1 January 2027 moves the bound.
  (v/add-reasoner kb :point :calendar :tightest-start-bound)
  (let [saturday '(InstantFn 2026 10 17 0 0 0)
        bound    #(v/ask kb (list 'tightestStartBoundOf W '?b) U)
        exact    #(remove (fn [t] (or (= W t) (= W (tp/thing-of t))))
                          (map '?t (v/ask kb (list 'instantEqual W '?t) U)))]
    (present! kb)
    (reading! kb [2026 10 17 9 0 0])
    (testing "the tightest known lower bound on W is the reading, after the start of Saturday"
      (is (= [{'?b '(InstantFn 2026 10 17 9 0 0)}] (bound)))
      (is (true? (v/query? kb [(list 'tightestStartBoundOf W '?b) (list 'instantBefore saturday '?b)]
                           U))))
    (testing "so W falls after the start of Saturday"
      (is (true? (v/ask? kb (list 'instantBefore saturday W) U))))
    (testing "and no instant other than W is derived equal to W, the reading included"
      (is (= :unknown (verdict kb (list 'instantEqual W '(InstantFn 2026 10 17 9 0 0)) U)))
      (is (empty? (exact))))
    (reading! kb [2027 1 1 0 0 0])
    (testing "a later reading moves the bound, and no instant other than W is derived equal to W"
      (is (= [{'?b '(InstantFn 2027 1 1 0 0 0)}] (bound)))
      (is (= :unknown (verdict kb (list 'instantEqual W '(InstantFn 2027 1 1 0 0 0)) U)))
      (is (empty? (exact))))))

(tu/deftest-kb a-distance-between-two-minute-starts-is-exact-and-between-two-unknown-instants-inside-them-is-bounded
  ;; Precision shows up in temporalDistance's answer, in its width. A minute's StartFn is one
  ;; sharp point, so the distance between the start of 14:32 on 17 May 1990 and the start of
  ;; 09:15 on 21 October 2026 is exact: 1149619380 seconds. An instant only known to fall
  ;; inside a minute (includesInstant) is a different term, so the distance between two such
  ;; instants is bounded, for a 120-second width. The dates are made up. The
  ;; coarser-precision cases are a-distance-between-two-unknown-instants-is-exactly-as-bounded-as-the-coarser-of-the-two-containing-intervals.
  (v/add-reasoner kb :point :calendar :metric-time)
  (doseq [s ['(dimensionOf Second Duration) '(conversionFactor Second Second 1)]]
    (v/assert kb s U))
  (testing "the distance between the two minutes' starts is exact"
    (is (= [{'?d '(QuantityFn 1149619380 Second)}]
           (v/ask kb '(temporalDistance (StartFn (DatetimeFn "1990-05-17T14:32"))
                                        (StartFn (DatetimeFn "2026-10-21T09:15")) ?d) U))))
  (tu/with-terms [X Y]
    (v/assert kb (list 'includesInstant '(DatetimeFn "1990-05-17T14:32") X) U)
    (v/assert kb (list 'includesInstant '(DatetimeFn "2026-10-21T09:15") Y) U)
    (testing "two unknown instants inside those same-precision minutes give a bounded distance, not an exact one"
      (is (= [{'?d '(QuantityIntervalFn 1149619320 1149619440 Second)}]
             (v/ask kb (list 'temporalDistance X Y '?d) U))))))

(tu/deftest-kb a-distance-from-a-minute-start-to-a-lower-bound-on-w-is-a-lower-bound
  ;; W reached only through lower-bound readings does not give an exact distance. The minute
  ;; is the control's, and the reading floor is 09:00 on 17 October 2026 (both made up). The
  ;; distance to the reading's own moment is exact and is a lower bound on the distance to W;
  ;; the distance to W has no finite upper bound, so temporalDistance returns nothing exact
  ;; and nothing bounded.
  (v/add-reasoner kb :point :calendar :metric-time)
  (present! kb)
  (doseq [s ['(dimensionOf Second Duration) '(conversionFactor Second Second 1)]]
    (v/assert kb s U))
  (reading! kb [2026 10 17 9 0 0])
  (testing "the distance down to the reading floor is exact: a lower bound on the distance to W"
    (is (= [{'?d '(QuantityFn 1149272880 Second)}]
           (v/ask kb '(temporalDistance (StartFn (DatetimeFn "1990-05-17T14:32"))
                                        (InstantFn 2026 10 17 9 0 0) ?d) present))))
  (testing "no exact or bounded distance to W itself is returned"
    (is (empty? (v/ask kb (list 'temporalDistance '(StartFn (DatetimeFn "1990-05-17T14:32")) W '?d)
                       present)))))

(tu/deftest-kb a-distance-between-two-unknown-instants-is-exactly-as-bounded-as-the-coarser-of-the-two-containing-intervals
  ;; Varies the precision of each side's containing interval on its own, the other held at
  ;; the minute. Each side is an unknown instant stated only to fall inside a calendar
  ;; interval (includesInstant), so even the minute/minute row is bounded and not exact
  ;; (a-distance-between-two-minute-starts-is-exact-and-between-two-unknown-instants-inside-them-is-bounded).
  ;; The interval's end is exclusive, so the tightest bound is [start(later) − end(earlier),
  ;; end(later) − start(earlier)]. The dates are made up, and the width grows as either side
  ;; is cut coarser: 120 seconds for two minutes, 86460 for a minute against a day, 172800
  ;; for two days, and 2678460 for a minute against a month.
  (v/add-reasoner kb :point :calendar :metric-time)
  (doseq [s ['(dimensionOf Second Duration) '(conversionFactor Second Second 1)]]
    (v/assert kb s U))
  (let [minute-ref '(DatetimeFn "2026-10-21T09:15")
        day-ref    '(DayFn 2026 10 21)
        gap        (fn [x y] (v/ask kb (list 'temporalDistance x y '?d) U))]
    (tu/with-terms [XMinute XDay XMonth YMinute YDay]
      (v/assert kb (list 'includesInstant '(DatetimeFn "1990-05-17T14:32") XMinute) U)
      (v/assert kb (list 'includesInstant '(DayFn 1990 5 17) XDay) U)
      (v/assert kb (list 'includesInstant '(MonthFn 1990 5) XMonth) U)
      (v/assert kb (list 'includesInstant minute-ref YMinute) U)
      (v/assert kb (list 'includesInstant day-ref YDay) U)
      (testing "both sides to the minute: bounded to a 120-second width"
        (is (= [{'?d '(QuantityIntervalFn 1149619320 1149619440 Second)}] (gap XMinute YMinute))))
      (testing "the earlier side to the day, the later to the minute: bounded to an 86460-second width"
        (is (= [{'?d '(QuantityIntervalFn 1149585300 1149671760 Second)}] (gap XDay YMinute))))
      (testing "the earlier side to the minute, the later to the day: bounded to an 86460-second width"
        (is (= [{'?d '(QuantityIntervalFn 1149586020 1149672480 Second)}] (gap XMinute YDay))))
      (testing "both sides to the day: bounded to a 172800-second width"
        (is (= [{'?d '(QuantityIntervalFn 1149552000 1149724800 Second)}] (gap XDay YDay))))
      (testing "the earlier side to the month, the later to the minute: bounded to a 2678460-second width"
        (is (= [{'?d '(QuantityIntervalFn 1148375700 1151054160 Second)}] (gap XMonth YMinute)))))))

(tu/deftest-kb a-reading-places-w-after-a-past-year-and-inside-no-year
  ;; A reading of 17 October 2026 places W after all of 2000, and, with no upper bound,
  ;; inside no year: not even 2026.  So the real world's present sits under no year
  ;; slice, and a fact of the real world's 2026 slice is not known to hold in it.
  (declare-cxtimefn! kb)
  (v/add-reasoner kb :point :calendar)
  (present! kb)
  (reading! kb [2026 10 17 9 0 0])
  (testing "W is after the end of 2000"
    (is (true? (v/ask? kb (list 'instantNotBefore W '(InstantFn 2001 1 1 0 0 0)) U))))
  (testing "and whether 2026 includes W is unknown"
    (is (= :unknown (verdict kb (list 'includesInstant '(YearFn 2026) W) U))))
  (tu/with-terms [p]
    (v/assert kb (list p) (real-slice '(YearFn 2026)))
    (testing "so a fact of the real world's 2026 slice is not known in the present"
      (is (not (v/ask? kb (list p) present))))))

(tu/deftest-kb a-reading-at-a-named-moment-places-w-after-a-named-past-year-and-inside-no-named-year
  ;; The reified twin of a-reading-places-w-after-a-past-year-and-inside-no-year: the
  ;; end of 2000, the reading and the years are named, and the calendar's placement of
  ;; the reading (after the end of 2000, inside 2026) is stated.  W is a named
  ;; time_point, so the point prover composes the reading's lower bound on W with the
  ;; stated order of the two named moments.
  (declare-cxtimefn! kb)
  (v/add-reasoner kb :point)
  (present! kb)
  (tu/with-terms [Y2000 Y2026 End2000 Read]
    (times! kb [Y2000 Y2026] [End2000 Read]
            ['endOf Y2000 End2000] ['instantBefore End2000 Read] ['includesInstant Y2026 Read])
    (reading-at! kb Read)
    (testing "W is after the end of the named 2000"
      (is (true? (v/ask? kb (list 'instantNotBefore W End2000) U))))
    (testing "and whether the named 2026 includes W is unknown"
      (is (= :unknown (verdict kb (list 'includesInstant Y2026 W) U))))
    (tu/with-terms [p]
      (v/assert kb (list p) (real-slice Y2026))
      (testing "so a fact of the real world's named 2026 slice is not known in the present"
        (is (not (v/ask? kb (list p) present)))))))

(tu/deftest-kb a-past-slice-of-the-real-world-sees-the-real-world-and-not-what-holds-in-the-present
  ;; The real world's slice of 2000 sits under its monad CxRealWorld, as any slice sits
  ;; under its monad, and beside the present slice rather than under it: what holds in
  ;; the present need not have held in 2000.
  (declare-cxtimefn! kb)
  (tu/with-terms [p q r]
    (let [y2000 (real-slice '(YearFn 2000))]
      (v/assert kb (list p) 'CxRealWorld)
      (v/assert kb (list q) (present! kb))
      (v/assert kb (list r) y2000)
      (testing "the 2000 slice sees a fact of the real world at large"
        (is (true? (v/ask? kb (list p) y2000))))
      (testing "and not a fact true in the present"
        (is (not (v/ask? kb (list q) y2000)))
        (is (= :unknown (verdict kb (list q) y2000)))))))

(tu/deftest-kb the-real-world-covers-all-time-and-its-existence-bounded-facts-go-in-a-slice
  (declare-cxtimefn! kb)
  (tu/with-terms [Ann]
    (v/assert kb (list 'human Ann) 'CxRealWorld)
    (v/assert kb (list 'human Ann) (present! kb))
    (is (= :unknown (verdict kb (list 'human Ann) 'CxRealWorld)))
    (is (= :true (verdict kb (list 'human Ann) present)))
    (testing "CxRealWorld states Forever, so the fact infers no slice"
      (is (= [{'?t 'Forever}] (v/ask kb '(cxTimeOf CxRealWorld ?t) 'CxRealWorld)))
      (is (not (v/ask? kb '(time_slice_context CxRealWorld) U))))))

(tu/deftest-kb an-eternal-fact-is-visible-from-the-present-and-from-every-slice
  ;; The eternal case from every vantage, not one year: a fact stated unsliced in
  ;; CxUniverse holds in the present, in the past and the future, along the real world and
  ;; along a story, at a year and at a day.
  (declare-cxtimefn! kb)
  (tu/with-terms [p CxStory]
    (v/assert kb (list 'genlCx CxStory 'CxWell) U)
    (v/assert kb (list p) U)
    (testing "control: from the real world's present"
      (is (true? (v/ask? kb (list p) (present! kb)))))
    (doseq [ctx [(real-slice '(YearFn 2000)) (real-slice '(YearFn 2100))
                 (real-slice '(DayFn 2000 2 29)) (slice CxStory '(YearFn 2000))
                 (slice CxStory '(MonthFn 1066 10))]]
      (testing (str "from " (pr-str ctx))
        (is (true? (v/ask? kb (list p) ctx)))))))

(tu/deftest-kb an-eternal-fact-is-visible-from-every-slice-along-a-monad-placed-by-genlmonad
  ;; The genlMonad twin of an-eternal-fact-is-visible-from-the-present-and-from-every-slice.
  (declare-cxtimefn! kb)
  (tu/with-terms [p CxStory]
    (v/assert kb (list 'genlCx CxStory 'CxWell) U)
    (v/assert kb (list p) U)
    (testing "control: from the real world's present"
      (is (true? (v/ask? kb (list p) (present! kb)))))
    (doseq [ctx [(real-slice '(YearFn 2000)) (real-slice '(YearFn 2100))
                 (real-slice '(DayFn 2000 2 29)) (slice CxStory '(YearFn 2000))
                 (slice CxStory '(MonthFn 1066 10))]]
      (testing (str "from " (pr-str ctx))
        (is (true? (v/ask? kb (list p) ctx)))))))

(tu/deftest-kb a-fluent-started-in-a-past-slice-holds-at-w
  ;; Projection to the present: a state started in June 2000, stated in the real world's
  ;; 2000 slice, that nothing has ended since, holds at W, and the reading is what puts W
  ;; after June 2000.  The question is asked in the present slice, which does not see the
  ;; 2000 slice: only the fluent crosses, by inertia, and a plain fact of 2000 does not.
  (declare-cxtimefn! kb)
  (v/add-reasoner kb :calendar :point)
  (reading! kb [2026 10 17 9 0 0])
  (tu/with-terms [StateFn Thing Start p]
    (let [f   (fluent! kb StateFn Thing)
          y2k (real-slice '(YearFn 2000))]
      (happened! kb y2k Start 'initiates f '(InstantFn 2000 6 1 12 0 0))
      (v/assert kb (list p) y2k)
      (testing "the state holds at W"
        (is (true? (v/query? kb (list 'holdsAt f W) present {:max-depth 3}))))
      (testing "and a plain fact of 2000 is not projected"
        (is (not (v/ask? kb (list p) present)))))))

(tu/deftest-kb a-fluent-started-at-a-named-moment-in-a-past-named-slice-holds-at-w
  ;; The reified twin of a-fluent-started-in-a-past-slice-holds-at-w: the start, the
  ;; reading and the year are named, the start stated inside the year and before the
  ;; reading.  The point prover takes the place of the calendar clock.
  (declare-cxtimefn! kb)
  (v/add-reasoner kb :point)
  (tu/with-terms [StateFn Thing Start p Y2000 Began Read]
    (times! kb [Y2000] [] ['includesInstant Y2000 Began])
    (chain! kb Began Read)
    (reading-at! kb Read)
    (let [f   (fluent! kb StateFn Thing)
          y2k (real-slice Y2000)]
      (happened! kb y2k Start 'initiates f Began)
      (v/assert kb (list p) y2k)
      (testing "the state holds at W"
        (is (true? (v/query? kb (list 'holdsAt f W) present {:max-depth 3}))))
      (testing "and a plain fact of the named 2000 is not projected"
        (is (not (v/ask? kb (list p) present)))))))

(tu/deftest-kb a-fluent-ended-after-the-past-slice-does-not-hold-at-w
  ;; No projection past a terminating event: two states start in 2000, one is ended in
  ;; 2005 (stated in the 2005 slice), and only the other holds at W.  The first half is the
  ;; positive control, so the second is not answered by projection being absent.
  (declare-cxtimefn! kb)
  (v/add-reasoner kb :calendar :point)
  (reading! kb [2026 10 17 9 0 0])
  (tu/with-terms [StateFn Kept Ended Start Stop]
    (let [kept  (fluent! kb StateFn Kept)
          ended (list StateFn Ended)
          y2k   (real-slice '(YearFn 2000))]
      (happened! kb y2k Start 'initiates kept '(InstantFn 2000 6 1 12 0 0))
      (v/assert kb (list 'initiates Start ended '(InstantFn 2000 6 1 12 0 0)) y2k)
      (happened! kb (real-slice '(YearFn 2005)) Stop 'terminates ended '(InstantFn 2005 3 1 12 0 0))
      (testing "the state nothing ended holds at W"
        (is (true? (v/query? kb (list 'holdsAt kept W) present {:max-depth 3}))))
      (testing "the state ended in 2005 does not"
        (is (not (v/query? kb (list 'holdsAt ended W) present {:max-depth 3})))))))

(tu/deftest-kb a-fluent-ended-at-a-named-moment-before-the-reading-does-not-hold-at-w
  ;; The reified twin of a-fluent-ended-after-the-past-slice-does-not-hold-at-w.
  (declare-cxtimefn! kb)
  (v/add-reasoner kb :point)
  (tu/with-terms [StateFn Kept Ended Start Stop Y2000 Y2005 Began Stopped Read]
    (times! kb [Y2000 Y2005] [] ['includesInstant Y2000 Began] ['includesInstant Y2005 Stopped])
    (chain! kb Began Stopped Read)
    (reading-at! kb Read)
    (let [kept  (fluent! kb StateFn Kept)
          ended (list StateFn Ended)
          y2k   (real-slice Y2000)]
      (happened! kb y2k Start 'initiates kept Began)
      (v/assert kb (list 'initiates Start ended Began) y2k)
      (happened! kb (real-slice Y2005) Stop 'terminates ended Stopped)
      (testing "the state nothing ended holds at W"
        (is (true? (v/query? kb (list 'holdsAt kept W) present {:max-depth 3}))))
      (testing "the state ended before the reading does not"
        (is (not (v/query? kb (list 'holdsAt ended W) present {:max-depth 3})))))))

(tu/deftest-kb a-fluent-ended-after-the-reading-is-not-known-to-hold-at-w
  ;; The bound cuts both ways: a state started in 2000 and ended on 1 March 2030 held at
  ;; the reading of 17 October 2026, but W may be past 2030, so whether it holds at W is
  ;; unknown, where a state nothing ended holds.
  (declare-cxtimefn! kb)
  (v/add-reasoner kb :calendar :point)
  (reading! kb [2026 10 17 9 0 0])
  (tu/with-terms [StateFn Kept Ended Start Stop]
    (let [kept  (fluent! kb StateFn Kept)
          ended (list StateFn Ended)
          y2k   (real-slice '(YearFn 2000))]
      (happened! kb y2k Start 'initiates kept '(InstantFn 2000 6 1 12 0 0))
      (v/assert kb (list 'initiates Start ended '(InstantFn 2000 6 1 12 0 0)) y2k)
      (happened! kb (real-slice '(YearFn 2030)) Stop 'terminates ended '(InstantFn 2030 3 1 12 0 0))
      (testing "the state nothing ended still holds at W"
        (is (true? (v/query? kb (list 'holdsAt kept W) present {:max-depth 3}))))
      (testing "the state ended in 2030 is unknown at W, neither held nor ended"
        (is (= :unknown (verdict kb (list 'holdsAt ended W) present)))
        (is (not (v/query? kb (list 'holdsAt ended W) present {:max-depth 3})))))))

(tu/deftest-kb a-fluent-ended-at-a-named-moment-after-the-reading-is-not-known-to-hold-at-w
  ;; The reified twin of a-fluent-ended-after-the-reading-is-not-known-to-hold-at-w.
  (declare-cxtimefn! kb)
  (v/add-reasoner kb :point)
  (tu/with-terms [StateFn Kept Ended Start Stop Y2000 Y2030 Began Read Stopped]
    (times! kb [Y2000 Y2030] [] ['includesInstant Y2000 Began] ['includesInstant Y2030 Stopped])
    (chain! kb Began Read Stopped)
    (reading-at! kb Read)
    (let [kept  (fluent! kb StateFn Kept)
          ended (list StateFn Ended)
          y2k   (real-slice Y2000)]
      (happened! kb y2k Start 'initiates kept Began)
      (v/assert kb (list 'initiates Start ended Began) y2k)
      (happened! kb (real-slice Y2030) Stop 'terminates ended Stopped)
      (testing "the state nothing ended still holds at W"
        (is (true? (v/query? kb (list 'holdsAt kept W) present {:max-depth 3}))))
      (testing "the state ended after the reading is unknown at W, neither held nor ended"
        (is (= :unknown (verdict kb (list 'holdsAt ended W) present)))
        (is (not (v/query? kb (list 'holdsAt ended W) present {:max-depth 3})))))))

(tu/deftest-kb projection-from-the-present-into-a-dated-future-slice-is-unknown-with-only-lower-bounds
  ;; Projection forward with the present held only by lower bounds. W has no upper bound, so
  ;; no dated slice is known to lie after it, and a state observed at W is neither held nor
  ;; refuted there. This passes today because no slice sees anything. A dated future is asked
  ;; from a dated fact, not from the present: projecting forward needs an upper bound on W,
  ;; and an upper bound goes stale, so the verdict stays unknown.
  (declare-cxtimefn! kb)
  (v/add-reasoner kb :calendar :point)
  (reading! kb [2026 10 17 9 0 0])
  (tu/with-terms [StateFn Kept]
    (let [kept (fluent! kb StateFn Kept)
          t27  '(InstantFn 2027 1 1 0 0 0)
          y27  (real-slice '(YearFn 2027))]
      (v/assert kb (list 'holdsAt kept W) (present! kb))
      (testing "control: it holds at W, as stated"
        (is (true? (v/ask? kb (list 'holdsAt kept W) present))))
      (testing "it is unknown at the start of 2027, which W may be past"
        (is (= :unknown (verdict kb (list 'holdsAt kept t27) y27)))))))

(tu/deftest-kb projection-from-the-present-into-a-named-future-slice-is-unknown-with-only-lower-bounds
  ;; The reified twin of projection-from-the-present-into-a-dated-future-slice-is-unknown-with-only-lower-bounds:
  ;; the reading and the later moment are named, the reading stated first.  Correct by
  ;; design, with the present held only by lower bounds.
  (declare-cxtimefn! kb)
  (v/add-reasoner kb :point)
  (tu/with-terms [StateFn Kept Read Later Y2027]
    (times! kb [Y2027] [] ['includesInstant Y2027 Later])
    (chain! kb Read Later)
    (reading-at! kb Read)
    (let [kept (fluent! kb StateFn Kept)
          y27  (real-slice Y2027)]
      (v/assert kb (list 'holdsAt kept W) (present! kb))
      (testing "control: it holds at W, as stated"
        (is (true? (v/ask? kb (list 'holdsAt kept W) present))))
      (testing "it is unknown at the later named moment, which W may be past"
        (is (= :unknown (verdict kb (list 'holdsAt kept Later) y27)))))))

(tu/deftest-kb a-state-holding-at-w-is-unknown-at-a-dated-past-moment
  ;; Projection backward, with the present held only by lower bounds.  The reading puts the start of
  ;; 2025 before W, so the order is known, but a state stated to hold at W says nothing
  ;; about an earlier moment: it may have started after it.  Inertia carries a state
  ;; forward from where it started, never back from where it is observed.  Correct by
  ;; design.
  (declare-cxtimefn! kb)
  (v/add-reasoner kb :calendar :point)
  (reading! kb [2026 10 17 9 0 0])
  (tu/with-terms [StateFn Kept]
    (let [kept (fluent! kb StateFn Kept)
          t25  '(InstantFn 2025 1 1 0 0 0)
          y25  (real-slice '(YearFn 2025))]
      (v/assert kb (list 'holdsAt kept W) (present! kb))
      (testing "control: it holds at W, as stated"
        (is (true? (v/ask? kb (list 'holdsAt kept W) present))))
      (testing "it is unknown at the start of 2025, which is before W"
        (is (= :unknown (verdict kb (list 'holdsAt kept t25) y25)))))))

(tu/deftest-kb a-state-holding-at-w-is-unknown-at-a-named-past-moment
  ;; The reified twin of a-state-holding-at-w-is-unknown-at-a-dated-past-moment: the
  ;; earlier moment and the reading are named, the earlier moment stated first.  Correct
  ;; by design.
  (declare-cxtimefn! kb)
  (v/add-reasoner kb :point)
  (tu/with-terms [StateFn Kept Earlier Read Y2025]
    (times! kb [Y2025] [] ['includesInstant Y2025 Earlier])
    (chain! kb Earlier Read)
    (reading-at! kb Read)
    (let [kept (fluent! kb StateFn Kept)
          y25  (real-slice Y2025)]
      (v/assert kb (list 'holdsAt kept W) (present! kb))
      (testing "control: it holds at W, as stated"
        (is (true? (v/ask? kb (list 'holdsAt kept W) present))))
      (testing "it is unknown at the earlier named moment"
        (is (= :unknown (verdict kb (list 'holdsAt kept Earlier) y25)))))))

(tu/deftest-kb a-fluent-started-in-a-past-slice-holds-at-a-later-dated-past-moment
  ;; Projection between two past slices: a state started in June 2000, stated in the real
  ;; world's 2000 slice, that nothing has ended, holds at the start of 2025, asked in the
  ;; 2025 slice.  The calendar fields put 2025 after June 2000; no reading is needed.  A
  ;; plain fact of 2000 is not projected.
  (declare-cxtimefn! kb)
  (v/add-reasoner kb :calendar :point)
  (tu/with-terms [StateFn Thing Start p]
    (let [f   (fluent! kb StateFn Thing)
          y2k (real-slice '(YearFn 2000))
          t25 '(InstantFn 2025 1 1 0 0 0)
          y25 (real-slice '(YearFn 2025))]
      (happened! kb y2k Start 'initiates f '(InstantFn 2000 6 1 12 0 0))
      (v/assert kb (list p) y2k)
      (testing "the state holds at the start of 2025"
        (is (true? (v/query? kb (list 'holdsAt f t25) y25 {:max-depth 3}))))
      (testing "and a plain fact of 2000 is not projected"
        (is (not (v/ask? kb (list p) y25)))))))

(tu/deftest-kb a-fluent-started-at-a-named-moment-holds-at-a-later-named-past-moment
  ;; The reified twin of a-fluent-started-in-a-past-slice-holds-at-a-later-dated-past-moment:
  ;; the start, the later moment and both years are named, the start stated first.  The
  ;; point prover takes the place of the calendar fields.
  (declare-cxtimefn! kb)
  (v/add-reasoner kb :point)
  (tu/with-terms [StateFn Thing Start p Y2000 Y2025 Began Later]
    (times! kb [Y2000 Y2025] []
            ['includesInstant Y2000 Began] ['includesInstant Y2025 Later])
    (chain! kb Began Later)
    (let [f   (fluent! kb StateFn Thing)
          y2k (real-slice Y2000)
          y25 (real-slice Y2025)]
      (happened! kb y2k Start 'initiates f Began)
      (v/assert kb (list p) y2k)
      (testing "the state holds at the later named moment"
        (is (true? (v/query? kb (list 'holdsAt f Later) y25 {:max-depth 3}))))
      (testing "and a plain fact of the named 2000 is not projected"
        (is (not (v/ask? kb (list p) y25)))))))

;; =========================================================================
;; Slices keyed by other kinds of time
;; =========================================================================
;; Every slice above is keyed by a calendar term or by a named interval ordered by
;; stated or Allen-entailed relations.  These key a slice by a moment, by a time with
;; gaps, and by the same month spelled two ways.

(tu/deftest-kb two-spellings-of-one-month-name-one-context
  ;; Stronger than two-spellings-of-one-month-see-each-others-facts: the two spellings
  ;; denote one interval, so they are one context, and a write through either lands in
  ;; the same cx/ constant.
  (declare-cxtimefn! kb)
  (testing "MonthFn and DatetimeFn for January 2000 reify to one cx/ context"
    (is (false? (:distinct? (two-spellings kb (slice '(MonthFn 2000 1))
                                           (slice '(DatetimeFn "2000-01"))))))))

(tu/deftest-kb two-names-of-one-interval-name-one-context
  ;; The reified twin of two-spellings-of-one-month-name-one-context: each write keeps the
  ;; cx/ constant its slot reifies to, and the stated identity makes the two one class.
  (declare-cxtimefn! kb)
  (tu/with-terms [JanA JanB]
    (times! kb [JanA JanB] [])
    (stated! kb ['intervalEqual JanA JanB] ['subintervalOf JanA JanB] ['subintervalOf JanB JanA])
    (testing "two names stated intervalEqual reify to two cx/ constants of one class"
      (let [[k1 k2] (written-twice kb (slice JanA) (slice JanB))]
        (is (true? (one-class? kb k1 k2)))))))

(tu/deftest-kb two-spellings-of-one-moment-name-one-context
  ;; The point twin of two-spellings-of-one-month-name-one-context.
  (declare-cxtimefn! kb)
  (testing "InstantFn and StartFn for midnight at the start of 2000 reify to one cx/ context"
    (is (false? (:distinct? (two-spellings kb (slice '(InstantFn 2000 1 1 0 0 0))
                                           (slice '(StartFn (MonthFn 2000 1))))))))
  (testing "control: the point network takes the two spellings for one moment"
    (v/add-reasoner kb :point)
    (is (true? (v/ask? kb '(instantEqual (InstantFn 2000 1 1 0 0 0) (StartFn (MonthFn 2000 1))) U)))))

(tu/deftest-kb two-names-of-one-monad-name-two-cx-constants-of-one-class
  ;; The monad-dimension twin of two-names-of-one-interval-name-one-context.
  (declare-cxtimefn! kb)
  (tu/with-terms [CxA CxB]
    (monads! kb CxA CxB)
    (v/assert kb (list 'equals CxA CxB) U)
    (let [[k1 k2 {:keys [first-sees-second? second-sees-first?]}]
          (written-twice kb (slice CxA '(YearFn 2000)) (slice CxB '(YearFn 2000)))]
      (testing "a write through either name lands in a cx/ constant of one class"
        (is (true? (one-class? kb k1 k2))))
      (testing "and each sees the other's fact"
        (is (true? first-sees-second?))
        (is (true? second-sees-first?))))))

(tu/deftest-kb a-fact-in-a-year-slice-holds-in-a-slice-keyed-by-an-instant-inside-it
  ;; Homogeneity, downward: a fact true throughout 2000 is true at each moment of 2000.
  ;; A slice keyed by an InstantFn moment is ordered under a slice keyed by an interval
  ;; that holds the moment (subtimeOf), which is not subintervalOf: a time_point is not a
  ;; time_interval.  Upward it does not hold, by design: a fact stated at one
  ;; moment of 2000 is not thereby true throughout 2000.
  (declare-cxtimefn! kb)
  (tu/with-terms [p q]
    (let [y2000    (slice '(YearFn 2000))
          noon     (slice '(InstantFn 2000 6 1 12 0 0))
          noon2001 (slice '(InstantFn 2001 6 1 12 0 0))]
      (v/assert kb (list p) y2000)
      (v/assert kb (list q) noon)
      (testing "the year's fact holds in the slice keyed by a moment inside the year"
        (is (true? (v/ask? kb (list p) noon))))
      (testing "and not in the slice keyed by a moment of 2001"
        (is (not (v/ask? kb (list p) noon2001))))
      (testing "the moment's own fact is not lifted to the year"
        (is (not (v/ask? kb (list q) y2000)))))))

(tu/deftest-kb a-fact-in-a-named-year-slice-holds-in-a-slice-keyed-by-a-named-moment-inside-it
  ;; The reified twin of a-fact-in-a-year-slice-holds-in-a-slice-keyed-by-an-instant-inside-it.
  ;; The calendar places noon of 1 June 2000 inside 2000 and noon of 1 June 2001 after its
  ;; end; here both are stated of a named year and two named moments.
  (declare-cxtimefn! kb)
  (tu/with-terms [p q Y2000 Noon Noon2001]
    (times! kb [Y2000] [Noon Noon2001]
            ['includesInstant Y2000 Noon] ['instantBefore (list 'EndFn Y2000) Noon2001])
    (let [y2000    (slice Y2000)
          noon     (slice Noon)
          noon2001 (slice Noon2001)]
      (v/assert kb (list p) y2000)
      (v/assert kb (list q) noon)
      (testing "the named year's fact holds in the slice keyed by a named moment inside it"
        (is (true? (v/ask? kb (list p) noon))))
      (testing "and not in the slice keyed by a moment after the year's end"
        (is (not (v/ask? kb (list p) noon2001))))
      (testing "the moment's own fact is not lifted to the year"
        (is (not (v/ask? kb (list q) y2000)))))))

(tu/deftest-kb a-slice-keyed-by-an-intermittent-time-sits-between-its-pieces-and-its-whole
  ;; An intermittent_time has gaps, so it is not a time_interval and subintervalOf, the
  ;; ordering CxTimeFn is declared over, does not apply to it.  The weekends of 2000 are
  ;; part of 2000, and 1 January 2000, a Saturday, is part of the weekends.  A slice keyed
  ;; by the weekends ought to see the year, and the Saturday's slice ought to see the
  ;; weekends'; 3 January 2000, a Monday, is in a gap and sees nothing of the weekends.
  (declare-cxtimefn! kb)
  (tu/with-terms [p q r Weekends2000]
    (v/assert kb (list 'intermittent_time Weekends2000) U)
    (v/assert kb (list 'partOf Weekends2000 '(YearFn 2000)) U)
    (v/assert kb (list 'partOf '(DayFn 2000 1 1) Weekends2000) U)
    (v/assert kb (list 'temporallyDisjoint '(DayFn 2000 1 3) Weekends2000) U)
    (let [year     (slice '(YearFn 2000))
          weekends (slice Weekends2000)
          saturday (slice '(DayFn 2000 1 1))
          monday   (slice '(DayFn 2000 1 3))]
      (v/assert kb (list p) year)
      (v/assert kb (list q) weekends)
      (v/assert kb (list r) monday)
      (testing "the weekends' slice sees the year's fact"
        (is (true? (v/ask? kb (list p) weekends))))
      (testing "a Saturday's slice sees the weekends' fact, and the year's"
        (is (true? (v/ask? kb (list q) saturday)))
        (is (true? (v/ask? kb (list p) saturday))))
      (testing "a Monday's slice sees the year's fact and not the weekends'"
        (is (true? (v/ask? kb (list p) monday)))
        (is (not (v/ask? kb (list q) monday)))))))

(tu/deftest-kb a-slice-keyed-by-an-intermittent-time-sits-between-its-named-pieces-and-its-named-whole
  ;; The reified twin of a-slice-keyed-by-an-intermittent-time-sits-between-its-pieces-and-its-whole:
  ;; the year, the Saturday and the Monday are named intervals, and what the calendar
  ;; fields say of them (both days inside the year, the Saturday before the Monday) is
  ;; stated beside the original's partOf and temporallyDisjoint facts.
  (declare-cxtimefn! kb)
  (tu/with-terms [p q r Weekends2000 Y2000 Sat Mon]
    (times! kb [Y2000 Sat Mon] []
            ['subintervalOf Sat Y2000] ['subintervalOf Mon Y2000] ['before Sat Mon])
    (v/assert kb (list 'intermittent_time Weekends2000) U)
    (v/assert kb (list 'partOf Weekends2000 Y2000) U)
    (v/assert kb (list 'partOf Sat Weekends2000) U)
    (v/assert kb (list 'temporallyDisjoint Mon Weekends2000) U)
    (let [year     (slice Y2000)
          weekends (slice Weekends2000)
          saturday (slice Sat)
          monday   (slice Mon)]
      (v/assert kb (list p) year)
      (v/assert kb (list q) weekends)
      (v/assert kb (list r) monday)
      (testing "the weekends' slice sees the named year's fact"
        (is (true? (v/ask? kb (list p) weekends))))
      (testing "the named Saturday's slice sees the weekends' fact, and the year's"
        (is (true? (v/ask? kb (list q) saturday)))
        (is (true? (v/ask? kb (list p) saturday))))
      (testing "the named Monday's slice sees the year's fact and not the weekends'"
        (is (true? (v/ask? kb (list p) monday)))
        (is (not (v/ask? kb (list q) monday)))))))

(tu/deftest-kb an-instant-on-a-weekend-day-sees-the-weekends-and-an-instant-in-a-gap-does-not
  ;; The point twin of a-slice-keyed-by-an-intermittent-time-sits-between-its-pieces-and-its-whole:
  ;; noon on the Saturday and noon on the Monday in place of the two days.  A moment inside
  ;; a piece of an intermittent time is inside it, and a moment in a gap is not.
  (declare-cxtimefn! kb)
  (tu/with-terms [p q r Weekends2000]
    (v/assert kb (list 'intermittent_time Weekends2000) U)
    (v/assert kb (list 'partOf Weekends2000 '(YearFn 2000)) U)
    (v/assert kb (list 'partOf '(DayFn 2000 1 1) Weekends2000) U)
    (v/assert kb (list 'temporallyDisjoint '(DayFn 2000 1 3) Weekends2000) U)
    (let [year     (slice '(YearFn 2000))
          weekends (slice Weekends2000)
          saturday (slice '(InstantFn 2000 1 1 12 0 0))
          monday   (slice '(InstantFn 2000 1 3 12 0 0))]
      (v/assert kb (list p) year)
      (v/assert kb (list q) weekends)
      (v/assert kb (list r) monday)
      (testing "a Saturday moment's slice sees the weekends' fact, and the year's"
        (is (true? (v/ask? kb (list q) saturday)))
        (is (true? (v/ask? kb (list p) saturday))))
      (testing "a Monday moment's slice sees the year's fact and not the weekends'"
        (is (true? (v/ask? kb (list p) monday)))
        (is (not (v/ask? kb (list q) monday)))))))

(tu/deftest-kb a-moment-in-a-stated-piece-of-a-time-with-gaps-is-inside-it-and-one-in-a-gap-is-not
  (declare-cxtimefn! kb)
  (doseq [[written? hour] [[true 13] [false 12]]]
    (tu/with-terms [p q Weekends2000 Sat]
      (let [sat-noon (slice (list 'InstantFn 2000 1 1 hour 0 0))
            mon-noon (slice (list 'InstantFn 2000 1 3 hour 0 0))]
        (v/assert kb (list p) (slice Weekends2000))
        (when written?
          (v/assert kb (list q) sat-noon)
          (v/assert kb (list q) mon-noon))
        (v/assert kb (list 'intermittent_time Weekends2000) U)
        (v/assert kb (list 'startOf Weekends2000 '(InstantFn 2000 1 1 0 0 0)) U)
        (v/assert kb (list 'endOf Weekends2000 '(InstantFn 2001 1 1 0 0 0)) U)
        (times! kb [Sat] []
                ['startOf Sat '(InstantFn 2000 1 1 0 0 0)] ['endOf Sat '(InstantFn 2000 1 2 0 0 0)]
                ['partOf Sat Weekends2000])
        (testing (str "written " written? ": with the piece stated last, noon on the Saturday sees the weekends' fact")
          (is (true? (v/ask? kb (list p) sat-noon))))
        (testing (str "written " written? ": noon on the Monday, between the bounds and in no piece, does not see it")
          (is (not (v/ask? kb (list p) mon-noon))))))))

(tu/deftest-kb a-moment-between-a-time-s-bounds-is-inside-it-while-the-time-is-believed-unbroken
  (declare-cxtimefn! kb)
  (doseq [way [:membership :edge]]
    (tu/with-terms [p q Span span_kind]
      (v/assert kb (list 'startOf Span '(InstantFn 2000 1 1 0 0 0)) U)
      (v/assert kb (list 'endOf Span '(InstantFn 2000 2 1 0 0 0)) U)
      (let [noon (slice '(InstantFn 2000 1 3 12 0 0))]
        (v/assert kb (list p) (slice Span))
        (v/assert kb (list q) noon)
        (testing (str way ": a time of no stated type holds no moment by its bounds")
          (is (not (v/ask? kb (list p) noon))))
        (let [h (if (= :membership way)
                  (v/assert kb (list 'time_interval Span) U)
                  (do (v/assert kb (list span_kind Span) U)
                      (v/assert kb (list 'genl span_kind 'time_interval) U)))]
          (testing (str way ": typing the time unbroken after the moment's slice is written orders the slice under it")
            (is (true? (v/ask? kb (list p) noon))))
          (v/retract! kb h)
          (testing (str way ": retracting the typing withdraws the order")
            (is (not (v/ask? kb (list p) noon)))))))))

(def ^:private unbroken-years
  "The count `unbroken-row` takes a fresh year from."
  (atom 0))

(defn- unbroken-typing
  "The sentences typing the time `t` unbroken the way `way` names: `(time_interval t)` for
  `:membership`, `(kind t)` and `(genl kind time_interval)` for `:edge`."
  [way t kind]
  (if (= :membership way)
    [(list 'time_interval t)]
    [(list kind t) (list 'genl kind 'time_interval)]))

(tu/deftest-kb a-time-is-read-unbroken-only-by-a-typing-cxuniverse-believes
  (declare-cxtimefn! kb)
  (doseq [way [:membership :edge], elsewhere [:monad :other]]
    (tu/with-terms [p q Span span_kind CxElse]
      (let [noon   (slice '(InstantFn 2000 1 3 12 0 0))
            typing (unbroken-typing way Span span_kind)
            row    [way elsewhere]]
        (v/assert kb (list 'startOf Span '(InstantFn 2000 1 1 0 0 0)) U)
        (v/assert kb (list 'endOf Span '(InstantFn 2000 2 1 0 0 0)) U)
        (v/assert kb (list p) (slice Span))
        (v/assert kb (list q) noon)
        (doseq [s typing] (v/assert kb s (if (= :monad elsewhere) 'CxMonad CxElse)))
        (is (not (v/ask? kb (list p) noon)) (str row " the typing outside CxUniverse orders nothing"))
        (let [hs (mapv #(v/assert kb % U) typing)]
          (is (true? (v/ask? kb (list p) noon)) (str row " the typing in CxUniverse orders the slice"))
          (run! #(v/retract! kb %) hs)
          (is (not (v/ask? kb (list p) noon)) (str row " retracting it leaves the typing outside")))))))

(defn- unbroken-row
  "Whether noon's slice sees the fact at a time's slice, as `[before after]`: once every
  premise is stated in the arrival `order` (of `:start`, `:end`, `:typing` and
  `:slices`), and once the typing sentence at index `drop` is retracted.  With
  `without?`, the typing step leaves that sentence out and nothing is retracted.  Each
  row bounds its time in a year of its own, so no two rows share a point-order link.  The
  `:default` twin of the order sweep is
  a-moment-between-a-time-s-bounds-is-inside-it-while-the-time-is-believed-unbroken."
  [kb way order drop without?]
  (tu/with-terms [p Span span_kind]
    (let [y      (+ 3000 (swap! unbroken-years inc))
          noon   (slice (list 'InstantFn y 1 3 12 0 0))
          typing (cond->> (map-indexed vector (unbroken-typing way Span span_kind))
                   without? (remove #(= drop (first %))))
          steps  {:start  #(v/assert kb (list 'startOf Span (list 'InstantFn y 1 1 0 0 0)) U)
                  :end    #(v/assert kb (list 'endOf Span (list 'InstantFn y 2 1 0 0 0)) U)
                  :typing #(into {} (map (fn [[i s]] [i (v/assert kb s U)])) typing)
                  :slices #(v/assert kb (list p) (slice Span))}
          hs     (into {} (map (fn [k] [k ((steps k))])) order)
          sees?  #(boolean (v/ask? kb (list p) noon))
          before (sees?)]
      (when-not without? (v/retract! kb (get (:typing hs) drop)))
      [before (sees?)])))

(tu/deftest-kb ^:slow a-moment-between-a-time-s-bounds-is-inside-it-in-every-order-of-its-premises
  (declare-cxtimefn! kb)
  (let [rows (for [way   [:membership :edge]
                   drop  (range (count (unbroken-typing way 'T 'k)))
                   :let  [without (peek (unbroken-row kb way [:start :end :typing :slices] drop true))]
                   order (tu/orders [:start :end :typing :slices])]
               [[way drop order] [true without] (unbroken-row kb way order drop false)])]
    (is (= (mapv second rows) (mapv peek rows)) (pr-str (mapv first rows)))))

;; =========================================================================
;; Ranges — a slice keyed by a time_interval given by its bounds
;; =========================================================================
;; A range such as 2000-01..2000-06 is written two ways. Each original is a named
;; time_interval whose startOf and endOf are stated as InstantFn moments, the bounds the
;; calendar clock computes for a calendar term. Its DatetimeRangeFn twin writes the same
;; range as (DatetimeRangeFn "2000-01" "2000-06") and states nothing: time.txt's two rules
;; give the term its bounds. Each test asks the slices to be ordered from the bounds alone,
;; with no subintervalOf and no Allen relation stated.

(defn- range!
  "Make `name` the time_interval from `start` to `end`, two InstantFn field vectors, its
  bounds written with the assert options `opts`."
  ([kb name start end] (range! kb name start end {}))
  ([kb name start end opts]
   (v/assert kb (list 'time_interval name) U)
   (v/assert kb (list 'startOf name (cons 'InstantFn start)) U opts)
   (v/assert kb (list 'endOf name (cons 'InstantFn end)) U opts)))

(defn- bounded!
  "Make `name` the time_interval from the moment `start` to the moment `end`, two terms,
  its bounds written with the assert options `opts`."
  ([kb name start end] (bounded! kb name start end {}))
  ([kb name start end opts]
   (v/assert kb (list 'time_interval name) U)
   (v/assert kb (list 'startOf name start) U opts)
   (v/assert kb (list 'endOf name end) U opts)))

(defn- range-bounds
  "The startOf and endOf the defining rules answer for the DatetimeRangeFn term `r`, as
  `[start end]` (each a vector of the answers), with the calendar clock registered."
  [kb r]
  [(mapv #(get % '?i) (v/query kb (list 'startOf r '?i) U {:max-depth 3}))
   (mapv #(get % '?i) (v/query kb (list 'endOf r '?i) U {:max-depth 3}))])

(tu/deftest-kb a-fact-in-a-range-is-visible-from-a-subrange-and-from-each-calendar-term-inside-it
  ;; The first quarter of 2000, and February to March inside it.
  (declare-cxtimefn! kb)
  (v/add-reasoner kb :calendar)
  (tu/with-terms [p Q1 FebMar]
    (range! kb Q1 [2000 1 1 0 0 0] [2000 4 1 0 0 0])
    (range! kb FebMar [2000 2 1 0 0 0] [2000 4 1 0 0 0])
    (v/assert kb (list p) (slice Q1))
    (doseq [inside [(slice FebMar) (slice '(MonthFn 2000 1)) (slice '(MonthFn 2000 3))
                    (slice '(DayFn 2000 2 15)) (slice '(DatetimeFn "2000-03-31T23"))]]
      (testing (str "the range's fact is visible from " (pr-str inside))
        (is (true? (v/ask? kb (list p) inside)))))
    (doseq [outside [(slice '(MonthFn 2000 4)) (slice '(YearFn 2000))]]
      (testing (str "and not from " (pr-str outside) ", which is not inside the range")
        (is (not (v/ask? kb (list p) outside)))))))

(tu/deftest-kb a-fact-in-a-range-bounded-by-named-moments-is-visible-from-each-named-time-inside-it
  ;; The reified twin of a-fact-in-a-range-is-visible-from-a-subrange-and-from-each-calendar-term-inside-it.
  ;; Every bound is a named moment, ordered by stated instantBefore facts in the order the
  ;; calendar gives the original's InstantFn bounds, and each calendar term the original
  ;; names is a named interval between two of them.  The point prover takes the place of
  ;; the calendar clock.
  (declare-cxtimefn! kb)
  (v/add-reasoner kb :point)
  (tu/with-terms [p Jan1 Feb1 Feb15 Feb16 Mar1 Mar31h23 Apr1 May1 Y2001
                  Q1 FebMar Jan Mar Feb15th LastHour Apr Y2000]
    (chain! kb Jan1 Feb1 Feb15 Feb16 Mar1 Mar31h23 Apr1 May1 Y2001)
    (doseq [[n s e] [[Q1 Jan1 Apr1] [FebMar Feb1 Apr1] [Jan Jan1 Feb1] [Mar Mar1 Apr1]
                     [Feb15th Feb15 Feb16] [LastHour Mar31h23 Apr1] [Apr Apr1 May1]
                     [Y2000 Jan1 Y2001]]]
      (bounded! kb n s e))
    (v/assert kb (list p) (slice Q1))
    (doseq [inside [FebMar Jan Mar Feb15th LastHour]]
      (testing (str "the range's fact is visible from " inside)
        (is (true? (v/ask? kb (list p) (slice inside))))))
    (doseq [outside [Apr Y2000]]
      (testing (str "and not from " outside ", which is not inside the range")
        (is (not (v/ask? kb (list p) (slice outside))))))))

(tu/deftest-kb a-fact-in-a-datetime-range-is-visible-from-a-subrange-and-from-each-calendar-term-inside-it
  ;; The DatetimeRangeFn twin of a-fact-in-a-range-is-visible-from-a-subrange-and-from-each-calendar-term-inside-it:
  ;; the first quarter is (DatetimeRangeFn "2000-01" "2000-03") and February to March
  ;; (DatetimeRangeFn "2000-02" "2000-03"), with nothing stated of either.  The control
  ;; is that the defining rules give each range the bounds the original states.
  (declare-cxtimefn! kb)
  (v/add-reasoner kb :calendar)
  (let [q1     '(DatetimeRangeFn "2000-01" "2000-03")
        febmar '(DatetimeRangeFn "2000-02" "2000-03")]
    (testing "control: the ranges begin and end where the original's stated bounds do"
      (is (= [['(InstantFn 2000 1 1 0 0 0)] ['(InstantFn 2000 4 1 0 0 0)]] (range-bounds kb q1)))
      (is (= [['(InstantFn 2000 2 1 0 0 0)] ['(InstantFn 2000 4 1 0 0 0)]] (range-bounds kb febmar))))
    (tu/with-terms [p]
      (v/assert kb (list p) (slice q1))
      (doseq [inside [(slice febmar) (slice '(MonthFn 2000 1)) (slice '(MonthFn 2000 3))
                      (slice '(DayFn 2000 2 15)) (slice '(DatetimeFn "2000-03-31T23"))]]
        (testing (str "the range's fact is visible from " (pr-str inside))
          (is (true? (v/ask? kb (list p) inside)))))
      (doseq [outside [(slice '(MonthFn 2000 4)) (slice '(YearFn 2000))]]
        (testing (str "and not from " (pr-str outside) ", which is not inside the range")
          (is (not (v/ask? kb (list p) outside))))))))

(tu/deftest-kb a-fact-in-a-range-holds-at-each-instant-inside-it
  ;; The point twin of a-fact-in-a-range-is-visible-from-a-subrange-and-from-each-calendar-term-inside-it:
  ;; moments in place of the subrange and the calendar terms.  Half-open: the range's
  ;; start is inside it and its end is not.
  (declare-cxtimefn! kb)
  (v/add-reasoner kb :calendar)
  (tu/with-terms [p Q1]
    (range! kb Q1 [2000 1 1 0 0 0] [2000 4 1 0 0 0])
    (v/assert kb (list p) (slice Q1))
    (doseq [inside ['(InstantFn 2000 1 1 0 0 0) '(InstantFn 2000 2 15 12 0 0)
                    '(InstantFn 2000 3 31 23 59 59)]]
      (testing (str "the range's fact holds at " (pr-str inside))
        (is (true? (v/ask? kb (list p) (slice inside))))))
    (doseq [outside ['(InstantFn 2000 4 1 0 0 0) '(InstantFn 1999 12 31 23 59 59)]]
      (testing (str "and not at " (pr-str outside) ", which is not inside the range")
        (is (not (v/ask? kb (list p) (slice outside))))))))

(tu/deftest-kb a-range-inside-a-month-sees-the-month-and-its-year
  ;; The converse direction: a range is ordered under the calendar terms containing it.
  (declare-cxtimefn! kb)
  (v/add-reasoner kb :calendar)
  (tu/with-terms [p q r MidFeb]
    (range! kb MidFeb [2000 2 10 0 0 0] [2000 2 20 0 0 0])
    (v/assert kb (list p) (slice '(MonthFn 2000 2)))
    (v/assert kb (list q) (slice '(YearFn 2000)))
    (v/assert kb (list r) (slice '(MonthFn 2000 3)))
    (testing "the range's slice sees February's fact and 2000's"
      (is (true? (v/ask? kb (list p) (slice MidFeb))))
      (is (true? (v/ask? kb (list q) (slice MidFeb)))))
    (testing "and not March's"
      (is (not (v/ask? kb (list r) (slice MidFeb)))))))

(tu/deftest-kb a-range-bounded-by-named-moments-inside-a-named-month-sees-the-month-and-its-year
  ;; The reified twin of a-range-inside-a-month-sees-the-month-and-its-year.
  (declare-cxtimefn! kb)
  (v/add-reasoner kb :point)
  (tu/with-terms [p q r Jan1 Feb1 Feb10 Feb20 Mar1 Apr1 Y2001 MidFeb Feb Y2000 Mar]
    (chain! kb Jan1 Feb1 Feb10 Feb20 Mar1 Apr1 Y2001)
    (doseq [[n s e] [[MidFeb Feb10 Feb20] [Feb Feb1 Mar1] [Y2000 Jan1 Y2001] [Mar Mar1 Apr1]]]
      (bounded! kb n s e))
    (v/assert kb (list p) (slice Feb))
    (v/assert kb (list q) (slice Y2000))
    (v/assert kb (list r) (slice Mar))
    (testing "the range's slice sees the named February's fact and the named 2000's"
      (is (true? (v/ask? kb (list p) (slice MidFeb))))
      (is (true? (v/ask? kb (list q) (slice MidFeb)))))
    (testing "and not the named March's"
      (is (not (v/ask? kb (list r) (slice MidFeb)))))))

(tu/deftest-kb a-datetime-range-inside-a-month-sees-the-month-and-its-year
  ;; The DatetimeRangeFn twin of a-range-inside-a-month-sees-the-month-and-its-year: the
  ;; tenth to the nineteenth of February, which ends when the nineteenth ends, at the
  ;; original's stated end.
  (declare-cxtimefn! kb)
  (v/add-reasoner kb :calendar)
  (let [midfeb '(DatetimeRangeFn "2000-02-10" "2000-02-19")]
    (testing "control: the range begins and ends where the original's stated bounds do"
      (is (= [['(InstantFn 2000 2 10 0 0 0)] ['(InstantFn 2000 2 20 0 0 0)]]
             (range-bounds kb midfeb))))
    (tu/with-terms [p q r]
      (v/assert kb (list p) (slice '(MonthFn 2000 2)))
      (v/assert kb (list q) (slice '(YearFn 2000)))
      (v/assert kb (list r) (slice '(MonthFn 2000 3)))
      (testing "the range's slice sees February's fact and 2000's"
        (is (true? (v/ask? kb (list p) (slice midfeb))))
        (is (true? (v/ask? kb (list q) (slice midfeb)))))
      (testing "and not March's"
        (is (not (v/ask? kb (list r) (slice midfeb))))))))

(tu/deftest-kb an-instant-inside-a-month-sees-the-month-and-its-year
  ;; The point twin of a-range-inside-a-month-sees-the-month-and-its-year: a moment of
  ;; February in place of the range inside it.
  (declare-cxtimefn! kb)
  (v/add-reasoner kb :calendar)
  (tu/with-terms [p q r]
    (let [noon (slice '(InstantFn 2000 2 15 12 0 0))]
      (v/assert kb (list p) (slice '(MonthFn 2000 2)))
      (v/assert kb (list q) (slice '(YearFn 2000)))
      (v/assert kb (list r) (slice '(MonthFn 2000 3)))
      (testing "the moment's slice sees February's fact and 2000's"
        (is (true? (v/ask? kb (list p) noon)))
        (is (true? (v/ask? kb (list q) noon))))
      (testing "and not March's"
        (is (not (v/ask? kb (list r) noon)))))))

(tu/deftest-kb two-partially-overlapping-ranges-and-their-intersection
  ;; January to June 2000 and April to September
  ;; 2000 overlap, and April to June is their intersection.  Unlike
  ;; partially-overlapping-slices-and-their-intersection, no relation between the
  ;; three is stated: the ordering comes from the bounds.
  (declare-cxtimefn! kb)
  (v/add-reasoner kb :calendar)
  (tu/with-terms [p q r JanJun AprSep AprJun]
    (range! kb JanJun [2000 1 1 0 0 0] [2000 7 1 0 0 0])
    (range! kb AprSep [2000 4 1 0 0 0] [2000 10 1 0 0 0])
    (range! kb AprJun [2000 4 1 0 0 0] [2000 7 1 0 0 0])
    (let [h1   (slice JanJun)
          h2   (slice AprSep)
          both (slice AprJun)]
      (v/assert kb (list p) h1)
      (v/assert kb (list q) h2)
      (v/assert kb (list r) both)
      (testing "the bounds entail the overlap and the intersection's place inside both"
        (is (true? (v/ask? kb (list 'overlaps JanJun AprSep) U)))
        (is (true? (v/ask? kb (list 'subintervalOf AprJun JanJun) U)))
        (is (true? (v/ask? kb (list 'subintervalOf AprJun AprSep) U))))
      (testing "neither overlapping range's slice sees the other's fact"
        (is (not (v/ask? kb (list q) h1)))
        (is (not (v/ask? kb (list p) h2))))
      (testing "the intersection's slice sees both"
        (is (true? (v/ask? kb (list p) both)))
        (is (true? (v/ask? kb (list q) both))))
      (testing "and neither overlapping slice sees the intersection's fact"
        (is (not (v/ask? kb (list r) h1)))
        (is (not (v/ask? kb (list r) h2))))
      (testing "May 2000, inside the intersection, sees all three"
        (doseq [s [p q r]]
          (is (true? (v/ask? kb (list s) (slice '(MonthFn 2000 5))))))))))

(tu/deftest-kb two-partially-overlapping-ranges-bounded-by-named-moments-and-their-intersection
  ;; The reified twin of two-partially-overlapping-ranges-and-their-intersection: the six
  ;; bounds are named moments in the calendar's order, and no relation between the ranges
  ;; is stated.  The point prover takes the place of the calendar clock, with the interval
  ;; prover beside it to read relations off the bounds.
  (declare-cxtimefn! kb)
  (v/add-reasoner kb :allen :point)
  (tu/with-terms [p q r Jan1 Apr1 May1 Jun1 Jul1 Oct1 JanJun AprSep AprJun May]
    (chain! kb Jan1 Apr1 May1 Jun1 Jul1 Oct1)
    (doseq [[n s e] [[JanJun Jan1 Jul1] [AprSep Apr1 Oct1] [AprJun Apr1 Jul1] [May May1 Jun1]]]
      (bounded! kb n s e))
    (let [h1   (slice JanJun)
          h2   (slice AprSep)
          both (slice AprJun)]
      (v/assert kb (list p) h1)
      (v/assert kb (list q) h2)
      (v/assert kb (list r) both)
      (testing "the bounds entail the overlap and the intersection's place inside both"
        (is (true? (v/ask? kb (list 'overlaps JanJun AprSep) U)))
        (is (true? (v/ask? kb (list 'subintervalOf AprJun JanJun) U)))
        (is (true? (v/ask? kb (list 'subintervalOf AprJun AprSep) U))))
      (testing "neither overlapping range's slice sees the other's fact"
        (is (not (v/ask? kb (list q) h1)))
        (is (not (v/ask? kb (list p) h2))))
      (testing "the intersection's slice sees both"
        (is (true? (v/ask? kb (list p) both)))
        (is (true? (v/ask? kb (list q) both))))
      (testing "and neither overlapping slice sees the intersection's fact"
        (is (not (v/ask? kb (list r) h1)))
        (is (not (v/ask? kb (list r) h2))))
      (testing "the named May, inside the intersection, sees all three"
        (doseq [s [p q r]]
          (is (true? (v/ask? kb (list s) (slice May)))))))))

(tu/deftest-kb two-partially-overlapping-datetime-ranges-and-their-intersection
  ;; The DatetimeRangeFn twin of two-partially-overlapping-ranges-and-their-intersection,
  ;; written as DatetimeRangeFn terms: (DatetimeRangeFn "2000-01" "2000-06") and
  ;; (DatetimeRangeFn "2000-04" "2000-09") overlap, and (DatetimeRangeFn "2000-04"
  ;; "2000-06") is their intersection.  Nothing is stated of any of the three.
  (declare-cxtimefn! kb)
  (v/add-reasoner kb :calendar)
  (let [jan-jun '(DatetimeRangeFn "2000-01" "2000-06")
        apr-sep '(DatetimeRangeFn "2000-04" "2000-09")
        apr-jun '(DatetimeRangeFn "2000-04" "2000-06")
        h1      (slice jan-jun)
        h2      (slice apr-sep)
        both    (slice apr-jun)]
    (testing "control: the ranges begin and end where the original's stated bounds do"
      (is (= [['(InstantFn 2000 1 1 0 0 0)] ['(InstantFn 2000 7 1 0 0 0)]] (range-bounds kb jan-jun)))
      (is (= [['(InstantFn 2000 4 1 0 0 0)] ['(InstantFn 2000 10 1 0 0 0)]] (range-bounds kb apr-sep)))
      (is (= [['(InstantFn 2000 4 1 0 0 0)] ['(InstantFn 2000 7 1 0 0 0)]] (range-bounds kb apr-jun))))
    (tu/with-terms [p q r]
      (v/assert kb (list p) h1)
      (v/assert kb (list q) h2)
      (v/assert kb (list r) both)
      (testing "the bounds entail the overlap and the intersection's place inside both"
        (is (true? (v/ask? kb (list 'overlaps jan-jun apr-sep) U)))
        (is (true? (v/ask? kb (list 'subintervalOf apr-jun jan-jun) U)))
        (is (true? (v/ask? kb (list 'subintervalOf apr-jun apr-sep) U))))
      (testing "neither overlapping range's slice sees the other's fact"
        (is (not (v/ask? kb (list q) h1)))
        (is (not (v/ask? kb (list p) h2))))
      (testing "the intersection's slice sees both"
        (is (true? (v/ask? kb (list p) both)))
        (is (true? (v/ask? kb (list q) both))))
      (testing "and neither overlapping slice sees the intersection's fact"
        (is (not (v/ask? kb (list r) h1)))
        (is (not (v/ask? kb (list r) h2))))
      (testing "May 2000, inside the intersection, sees all three"
        (doseq [s [p q r]]
          (is (true? (v/ask? kb (list s) (slice '(MonthFn 2000 5))))))))))

(tu/deftest-kb an-instant-in-the-intersection-of-two-overlapping-ranges-sees-both
  ;; The point twin of two-partially-overlapping-ranges-and-their-intersection: moments
  ;; in place of the intersection.  A moment has no extent, so it is in both ranges, in
  ;; one, or in neither, and two moments never overlap; the intersection is the stretch
  ;; whose moments are in both.
  (declare-cxtimefn! kb)
  (v/add-reasoner kb :calendar)
  (tu/with-terms [p q JanJun AprSep]
    (range! kb JanJun [2000 1 1 0 0 0] [2000 7 1 0 0 0])
    (range! kb AprSep [2000 4 1 0 0 0] [2000 10 1 0 0 0])
    (v/assert kb (list p) (slice JanJun))
    (v/assert kb (list q) (slice AprSep))
    (let [may (slice '(InstantFn 2000 5 15 12 0 0))
          feb (slice '(InstantFn 2000 2 15 12 0 0))
          aug (slice '(InstantFn 2000 8 15 12 0 0))]
      (testing "a moment in the intersection sees both ranges' facts"
        (is (true? (v/ask? kb (list p) may)))
        (is (true? (v/ask? kb (list q) may))))
      (testing "a moment in the first range only sees only its fact"
        (is (true? (v/ask? kb (list p) feb)))
        (is (not (v/ask? kb (list q) feb))))
      (testing "and a moment in the second range only sees only the second's"
        (is (true? (v/ask? kb (list q) aug)))
        (is (not (v/ask? kb (list p) aug)))))))

(tu/deftest-kb a-range-and-a-calendar-term-with-the-same-bounds-name-one-context
  ;; A range from the start of 2000 to the start of 2001, its bounds stated :monotonic, is
  ;; the year 2000: the two slices' cx/ constants are one class, as (MonthFn 2000 1) and
  ;; (DatetimeFn "2000-01") are one context (two-spellings-of-one-month-name-one-context).
  (declare-cxtimefn! kb)
  (v/add-reasoner kb :calendar)
  (tu/with-terms [Y2000]
    (range! kb Y2000 [2000 1 1 0 0 0] [2001 1 1 0 0 0] M)
    (testing "the bounds entail that the range and the year are one interval"
      (is (true? (v/ask? kb (list 'intervalEqual Y2000 '(YearFn 2000)) U))))
    (let [[k1 k2 {:keys [first-sees-second? second-sees-first?]}]
          (written-twice kb (slice Y2000) (slice '(YearFn 2000)))]
      (testing "a write through either lands in a cx/ constant of one class"
        (is (true? (one-class? kb k1 k2))))
      (testing "and each sees the other's fact"
        (is (true? first-sees-second?))
        (is (true? second-sees-first?))))))

(tu/deftest-kb two-ranges-with-the-same-named-bounds-name-one-context
  ;; The reified twin of a-range-and-a-calendar-term-with-the-same-bounds-name-one-context:
  ;; both ranges run between the same two named moments, their bounds stated :monotonic.
  (declare-cxtimefn! kb)
  (v/add-reasoner kb :allen :point)
  (tu/with-terms [Start End RangeA RangeB]
    (chain! kb Start End)
    (bounded! kb RangeA Start End M)
    (bounded! kb RangeB Start End M)
    (testing "the bounds entail that the two ranges are one interval"
      (is (true? (v/ask? kb (list 'intervalEqual RangeA RangeB) U))))
    (let [[k1 k2 {:keys [first-sees-second? second-sees-first?]}]
          (written-twice kb (slice RangeA) (slice RangeB))]
      (testing "a write through either lands in a cx/ constant of one class"
        (is (true? (one-class? kb k1 k2))))
      (testing "and each sees the other's fact"
        (is (true? first-sees-second?))
        (is (true? second-sees-first?))))))

(tu/deftest-kb a-datetime-range-and-a-calendar-term-with-the-same-bounds-name-one-context
  ;; The DatetimeRangeFn twin of a-range-and-a-calendar-term-with-the-same-bounds-name-one-context:
  ;; January through December 2000 is the year 2000.
  (declare-cxtimefn! kb)
  (v/add-reasoner kb :calendar)
  (let [jan-dec '(DatetimeRangeFn "2000-01" "2000-12")]
    (testing "control: the range begins and ends where the year does"
      (is (= [['(InstantFn 2000 1 1 0 0 0)] ['(InstantFn 2001 1 1 0 0 0)]] (range-bounds kb jan-dec))))
    (testing "the bounds entail that the range and the year are one interval"
      (is (true? (v/ask? kb (list 'intervalEqual jan-dec '(YearFn 2000)) U))))
    (let [{:keys [distinct? first-sees-second? second-sees-first?]}
          (two-spellings kb (slice jan-dec) (slice '(YearFn 2000)))]
      (testing "a write through either lands in one cx/ context"
        (is (false? distinct?)))
      (testing "and each sees the other's fact"
        (is (true? first-sees-second?))
        (is (true? second-sees-first?))))))

;; =========================================================================
;; CxChange — two transitions in a row
;; =========================================================================

(defn- narrative!
  "A fresh context below CxChange holding `facts`, returned."
  [kb facts]
  (let [ctx (tu/tmp-ctx "Story")]
    (v/assert kb (list 'genlCx ctx 'CxChange) 'CxChange)
    (run! #(v/assert kb % ctx) facts)
    ctx))

(defn- holds-at? [kb ctx f t]
  (v/query? kb (list 'holdsAt f t) ctx {:max-depth 3}))

(tu/deftest-kb a-state-that-goes-draft-ready-draft-follows-both-transitions
  ;; A document starts as a draft, is promoted to ready at T1, and demoted back to draft
  ;; at T2.  Each event initiates one state and terminates the other.  Draft holds before
  ;; T1 from `initially`, and after T2 from the demotion's initiation, so the second draft
  ;; is a second stretch of the same fluent.
  (tu/with-terms [DraftFn ReadyFn Doc Promote Demote T0 T1 T15 T2 T3]
    (let [draft (list DraftFn Doc)
          ready (list ReadyFn Doc)
          ctx   (narrative! kb
                            (concat
                             [(list 'result DraftFn 'fluent) (list 'result ReadyFn 'fluent)]
                             (for [t [T0 T1 T15 T2 T3]] (list 'time_point t))
                             [(list 'instantBefore T0 T1) (list 'instantBefore T1 T15)
                              (list 'instantBefore T15 T2) (list 'instantBefore T2 T3)
                              (list 'initially draft)
                              (list 'event Promote) (list 'event Demote)
                              (list 'happens Promote T1)
                              (list 'initiates Promote ready T1)
                              (list 'terminates Promote draft T1)
                              (list 'happens Demote T2)
                              (list 'initiates Demote draft T2)
                              (list 'terminates Demote ready T2)]))]
      (testing "draft before the promotion, ready between the two events"
        (is (holds-at? kb ctx draft T0))
        (is (not (holds-at? kb ctx ready T0)))
        (is (holds-at? kb ctx ready T15))
        (is (not (holds-at? kb ctx draft T15))))
      (testing "draft again after the demotion, and no longer ready"
        (is (holds-at? kb ctx draft T3))
        (is (not (holds-at? kb ctx ready T3))))
      (testing "at the instant of an event the old state still holds and the new one does not"
        (is (holds-at? kb ctx draft T1))
        (is (not (holds-at? kb ctx ready T1)))
        (is (holds-at? kb ctx ready T2))
        (is (not (holds-at? kb ctx draft T2))))
      (testing "the derived reasons are stored: ready was clipped between T1 and T3"
        (is (seq (v/sentexes-matching kb (list 'clipped T1 ready T3) ctx)))
        (is (seq (v/sentexes-matching kb (list 'clippedBefore draft T15) ctx)))))))

(tu/deftest-kb a-terminator-at-a-moment-no-order-places-blocks-inertia-indeterminate-or-not
  (doseq [vague? [false true] started? [true false]]
    ((if vague? #(tu/with-entailing (%)) #(%))
     (fn []
       (tu/with-terms [StateFn Doc Start Stop T1 T2 Tx]
         (let [f   (list StateFn Doc)
               ctx (narrative! kb
                               (concat
                                [(list 'result StateFn 'fluent) (list 'event Stop)
                                 (list 'instantBefore T1 T2)]
                                (for [t [T1 T2 Tx]] (list 'time_point t))
                                (when vague? [(list 'indeterminate_term Tx)])
                                (if started?
                                  [(list 'event Start) (list 'happens Start T1)
                                   (list 'initiates Start f T1)]
                                  [(list 'initially f)])))
               row (str (if vague?
                          (str "indeterminate moment under the entailing reading, since the"
                               " constraint-only reading holds inert a happens whose moment"
                               " believes indeterminate_term, separated from time_point")
                          "ordinary moment")
                        ", " (if started? "started at T1" "initially"))]
           (testing row
             (is (true? (holds-at? kb ctx f T2)) "nothing ends the fluent")
             (v/assert kb (list 'happens Stop Tx) ctx)
             (v/assert kb (list 'terminates Stop f Tx) ctx)
             (is (false? (holds-at? kb ctx f T2)) "a terminator no order places"))))))))

(tu/deftest-kb a-state-dated-by-calendar-moments-goes-draft-ready-draft-and-follows-both-transitions
  ;; The calendar twin of a-state-that-goes-draft-ready-draft-follows-both-transitions:
  ;; the five named moments become InstantFn moments in the same order, and what the
  ;; original states of them (each a time_point, each before the next) is stated of these.
  (tu/with-terms [DraftFn ReadyFn Doc Promote Demote]
    (let [[t0 t1 t15 t2 t3] (for [d [1 2 3 4 5]] (list 'InstantFn 2000 1 d 12 0 0))
          draft (list DraftFn Doc)
          ready (list ReadyFn Doc)
          ctx   (narrative! kb
                            (concat
                             [(list 'result DraftFn 'fluent) (list 'result ReadyFn 'fluent)]
                             (for [t [t0 t1 t15 t2 t3]] (list 'time_point t))
                             [(list 'instantBefore t0 t1) (list 'instantBefore t1 t15)
                              (list 'instantBefore t15 t2) (list 'instantBefore t2 t3)
                              (list 'initially draft)
                              (list 'event Promote) (list 'event Demote)
                              (list 'happens Promote t1)
                              (list 'initiates Promote ready t1)
                              (list 'terminates Promote draft t1)
                              (list 'happens Demote t2)
                              (list 'initiates Demote draft t2)
                              (list 'terminates Demote ready t2)]))]
      (testing "draft before the promotion, ready between the two events"
        (is (holds-at? kb ctx draft t0))
        (is (not (holds-at? kb ctx ready t0)))
        (is (holds-at? kb ctx ready t15))
        (is (not (holds-at? kb ctx draft t15))))
      (testing "draft again after the demotion, and no longer ready"
        (is (holds-at? kb ctx draft t3))
        (is (not (holds-at? kb ctx ready t3))))
      (testing "at the instant of an event the old state still holds and the new one does not"
        (is (holds-at? kb ctx draft t1))
        (is (not (holds-at? kb ctx ready t1)))
        (is (holds-at? kb ctx ready t2))
        (is (not (holds-at? kb ctx draft t2))))
      (testing "the derived reasons are stored: ready was clipped between the second and fifth moments"
        (is (seq (v/sentexes-matching kb (list 'clipped t1 ready t3) ctx)))
        (is (seq (v/sentexes-matching kb (list 'clippedBefore draft t15) ctx)))))))

(tu/deftest-kb a-state-in-a-narrative-placed-by-genlmonad-goes-draft-ready-draft
  ;; The genlMonad twin of a-state-that-goes-draft-ready-draft-follows-both-transitions.
  (tu/with-terms [DraftFn ReadyFn Doc Promote Demote T0 T1 T15 T2 T3]
    (let [draft (list DraftFn Doc)
          ready (list ReadyFn Doc)
          ctx   (narrative! kb
                            (concat
                             [(list 'result DraftFn 'fluent) (list 'result ReadyFn 'fluent)]
                             (for [t [T0 T1 T15 T2 T3]] (list 'time_point t))
                             [(list 'instantBefore T0 T1) (list 'instantBefore T1 T15)
                              (list 'instantBefore T15 T2) (list 'instantBefore T2 T3)
                              (list 'initially draft)
                              (list 'event Promote) (list 'event Demote)
                              (list 'happens Promote T1)
                              (list 'initiates Promote ready T1)
                              (list 'terminates Promote draft T1)
                              (list 'happens Demote T2)
                              (list 'initiates Demote draft T2)
                              (list 'terminates Demote ready T2)]))]
      (testing "draft before the promotion, ready between the two events"
        (is (holds-at? kb ctx draft T0))
        (is (not (holds-at? kb ctx ready T0)))
        (is (holds-at? kb ctx ready T15))
        (is (not (holds-at? kb ctx draft T15))))
      (testing "draft again after the demotion, and no longer ready"
        (is (holds-at? kb ctx draft T3))
        (is (not (holds-at? kb ctx ready T3))))
      (testing "at the instant of an event the old state still holds and the new one does not"
        (is (holds-at? kb ctx draft T1))
        (is (not (holds-at? kb ctx ready T1)))
        (is (holds-at? kb ctx ready T2))
        (is (not (holds-at? kb ctx draft T2))))
      (testing "the derived reasons are stored: ready was clipped between T1 and T3"
        (is (seq (v/sentexes-matching kb (list 'clipped T1 ready T3) ctx)))
        (is (seq (v/sentexes-matching kb (list 'clippedBefore draft T15) ctx)))))))

(defn- equality-narrative
  "A fluent started at T1 and stopped at T2, where T2 is ordered before T3 only through
  an `instantEqual`: T1 < T2, T2 = T2b, T2b < T3.  Returns `[ctx fluent T1 T3]`."
  [kb StateFn Thing Start Stop T1 T2 T2b T3]
  (let [f (list StateFn Thing)]
    [(narrative! kb
                 (concat
                  [(list 'result StateFn 'fluent)]
                  (for [t [T1 T2 T2b T3]] (list 'time_point t))
                  [(list 'instantBefore T1 T2) (list 'instantEqual T2 T2b)
                   (list 'instantBefore T2b T3)
                   (list 'event Start) (list 'event Stop)
                   (list 'happens Start T1) (list 'initiates Start f T1)
                   (list 'happens Stop T2) (list 'terminates Stop f T2)]))
     f T1 T3]))

(tu/deftest-kb clipped-reads-an-order-the-point-prover-entails-once-it-is-registered
  ;; docs/time.md ("What clipped can see") and CxChange.txt say an ordering only the
  ;; point calculus entails is not an edge and is not read by clipped.  With :point
  ;; registered it is: the forward join's instantBefore antecedent is answered by the
  ;; point prover, which carries support, so clipped fires through an instantEqual.
  (tu/with-terms [StateFn Thing Start Stop T1 T2 T2b T3]
    (let [[ctx f t1 t3] (equality-narrative kb StateFn Thing Start Stop T1 T2 T2b T3)]
      (testing "without :point, T1 is not ordered before T3, so neither clipped nor inertia reaches T3"
        (is (not (v/ask? kb (list 'instantBefore t1 t3) ctx)))
        (is (empty? (v/sentexes-matching kb (list 'clipped '?a f '?b) ctx)))
        (is (not (holds-at? kb ctx f t3))))))
  (v/add-reasoner kb :point)
  (tu/with-terms [StateFn Thing Start Stop T1 T2 T2b T3]
    (let [[ctx f t1 t3] (equality-narrative kb StateFn Thing Start Stop T1 T2 T2b T3)]
      (testing "with :point, T1 is before T3 through the equality, clipped fires, and inertia stops"
        (is (true? (v/ask? kb (list 'instantBefore t1 t3) ctx)))
        (is (seq (v/sentexes-matching kb (list 'clipped t1 f t3) ctx)))
        (is (not (holds-at? kb ctx f t3)))))))

(tu/deftest-kb clipped-reads-an-entailed-order-in-a-narrative-placed-by-genlmonad
  ;; The genlMonad twin of clipped-reads-an-order-the-point-prover-entails-once-it-is-registered.
  (tu/with-terms [StateFn Thing Start Stop T1 T2 T2b T3]
    (let [[ctx f t1 t3] (equality-narrative kb StateFn Thing Start Stop T1 T2 T2b T3)]
      (testing "without :point, T1 is not ordered before T3, so neither clipped nor inertia reaches T3"
        (is (not (v/ask? kb (list 'instantBefore t1 t3) ctx)))
        (is (empty? (v/sentexes-matching kb (list 'clipped '?a f '?b) ctx)))
        (is (not (holds-at? kb ctx f t3))))))
  (v/add-reasoner kb :point)
  (tu/with-terms [StateFn Thing Start Stop T1 T2 T2b T3]
    (let [[ctx f t1 t3] (equality-narrative kb StateFn Thing Start Stop T1 T2 T2b T3)]
      (testing "with :point, T1 is before T3 through the equality, clipped fires, and inertia stops"
        (is (true? (v/ask? kb (list 'instantBefore t1 t3) ctx)))
        (is (seq (v/sentexes-matching kb (list 'clipped t1 f t3) ctx)))
        (is (not (holds-at? kb ctx f t3)))))))

;; =========================================================================
;; Opt-in provers — the calendar clock and the instant-inclusion reader
;; =========================================================================
;; The interval, point, metric and duration provers each already have a test asking the
;; same question through the default registry and the registered prover; see the matrix.
;; The calendar clock and includesInstant did not.

(tu/deftest-kb the-calendar-clock-is-opt-in
  (testing "without :calendar a year has no computed start and 1999 does not meet 2000"
    (is (empty? (v/ask kb '(startOf (YearFn 2000) ?i) U)))
    (is (not (v/ask? kb '(meets (YearFn 1999) (YearFn 2000)) U))))
  (v/add-reasoner kb :calendar)
  (testing "with it, the same goals answer from the fields"
    (is (= [{'?i '(InstantFn 2000 1 1 0 0 0)}] (v/ask kb '(startOf (YearFn 2000) ?i) U)))
    (is (true? (v/ask? kb '(meets (YearFn 1999) (YearFn 2000)) U)))))

(tu/deftest-kb the-calendar-clock-is-opt-in-for-moments
  ;; The point twin of the-calendar-clock-is-opt-in: two InstantFn moments in place of two
  ;; years.
  (testing "without :calendar two moments a year apart are not ordered"
    (is (not (v/ask? kb '(instantBefore (InstantFn 1999 6 1 0 0 0) (InstantFn 2000 6 1 0 0 0)) U))))
  (v/add-reasoner kb :calendar)
  (testing "with it, the same goal answers from the fields"
    (is (true? (v/ask? kb '(instantBefore (InstantFn 1999 6 1 0 0 0) (InstantFn 2000 6 1 0 0 0)) U)))))

(tu/deftest-kb the-instant-inclusion-reader-is-opt-in
  (tu/with-terms [Party Noon Dusk]
    (doseq [s [(list 'instantBefore (list 'StartFn Party) Noon)
               (list 'instantBefore Noon (list 'EndFn Party))
               (list 'instantBefore (list 'EndFn Party) Dusk)]]
      (v/assert kb s U))
    (v/add-reasoner kb :point)
    (testing "with only :point, a moment inside a party's bounds is unknown"
      (is (= :unknown (verdict kb (list 'includesInstant Party Noon) U))))
    (v/add-reasoner kb :includes-instant)
    (testing "with :includes-instant, it is inside, and a moment after the end is not"
      (is (= :true (verdict kb (list 'includesInstant Party Noon) U)))
      (is (= :false (verdict kb (list 'includesInstant Party Dusk) U))))))

(tu/deftest-kb the-instant-inclusion-reader-is-opt-in-for-calendar-terms
  ;; The calendar twin of the-instant-inclusion-reader-is-opt-in: the party is a calendar
  ;; day and the two moments InstantFn moments, so the calendar places them and nothing is
  ;; stated.
  (let [day  '(DayFn 2000 1 1)
        noon '(InstantFn 2000 1 1 12 0 0)
        dusk '(InstantFn 2000 1 2 18 0 0)]
    (v/add-reasoner kb :point :calendar)
    (testing "with only :point and :calendar, a moment inside the day is unknown"
      (is (= :unknown (verdict kb (list 'includesInstant day noon) U))))
    (v/add-reasoner kb :includes-instant)
    (testing "with :includes-instant, it is inside, and a moment after the day's end is not"
      (is (= :true (verdict kb (list 'includesInstant day noon) U)))
      (is (= :false (verdict kb (list 'includesInstant day dusk) U))))))

;; =========================================================================
;; What the docs list as not reached, and ought to be
;; =========================================================================

(tu/deftest-kb a-stated-allen-relation-constrains-the-points
  ;; docs/time.md, "An Allen fact orders the points".  (before A B) means A ends before B
  ;; starts.
  (v/add-reasoner kb :allen :point)
  (tu/with-terms [A B]
    (v/assert kb (list 'before A B) U)
    (is (true? (v/ask? kb (list 'before A B) U)))
    (testing "A's end is before B's start, from (before A B)"
      (is (true? (v/ask? kb (list 'instantBefore (list 'EndFn A) (list 'StartFn B)) U))))))

(tu/deftest-kb a-stated-allen-relation-between-calendar-terms-constrains-their-points
  ;; The calendar twin of a-stated-allen-relation-constrains-the-points: the two intervals
  ;; are January and March 2000.  The stated relation does not decide this answer: the
  ;; instant network orders the calendar moments a goal mentions by their fields
  ;; (vaelii.impl.timepoint), so the end of January falls before the start of March with
  ;; or without it.
  (v/add-reasoner kb :allen :point :calendar)
  (let [jan '(MonthFn 2000 1)
        mar '(MonthFn 2000 3)]
    (v/assert kb (list 'before jan mar) U)
    (is (true? (v/ask? kb (list 'before jan mar) U)))
    (testing "January's end is before March's start, from (before January March)"
      (is (true? (v/ask? kb (list 'instantBefore (list 'EndFn jan) (list 'StartFn mar)) U))))))

(tu/deftest-kb a-stated-point-order-constrains-the-intervals
  ;; The point twin of a-stated-allen-relation-constrains-the-points, which runs the other
  ;; way: the order between A's end and B's start is stated, and the Allen relation
  ;; follows.
  (v/add-reasoner kb :allen :point)
  (tu/with-terms [A B]
    (v/assert kb (list 'instantBefore (list 'EndFn A) (list 'StartFn B)) U)
    (is (true? (v/ask? kb (list 'instantBefore (list 'EndFn A) (list 'StartFn B)) U)))
    (testing "A is before B, from A's end before B's start"
      (is (true? (v/ask? kb (list 'before A B) U))))))

(tu/deftest-kb a-calendar-term-is-a-node-of-the-allen-network
  ;; docs/time.md, "Reading the KB": the interval network relates the calendar terms among
  ;; its nodes and a goal's by their fields, so a stated relation to one month composes
  ;; with the relation between two months.
  (v/add-reasoner kb :allen :calendar)
  (tu/with-terms [Breakfast]
    (v/assert kb (list 'before Breakfast '(MonthFn 2000 1)) U)
    (testing "control: the clock orders the two months"
      (is (true? (v/ask? kb '(before (MonthFn 2000 1) (MonthFn 2000 3)) U))))
    (testing "a stated relation composes with a clock relation"
      (is (true? (v/ask? kb (list 'before Breakfast '(MonthFn 2000 3)) U))))))

(tu/deftest-kb a-stated-relation-composes-with-a-stated-relation-between-named-months
  ;; The reified twin of a-calendar-term-is-a-node-of-the-allen-network: the two months
  ;; are named, so the relation the clock computes between them is stated, and both
  ;; relations are nodes of the Allen network.  What the original reads off the fields
  ;; this reads off a stated fact.
  (v/add-reasoner kb :allen)
  (tu/with-terms [Breakfast Jan2000 Mar2000]
    (times! kb [Jan2000 Mar2000] [] ['before Jan2000 Mar2000])
    (v/assert kb (list 'before Breakfast Jan2000) U)
    (testing "control: the stated relation orders the two named months"
      (is (true? (v/ask? kb (list 'before Jan2000 Mar2000) U))))
    (testing "a stated relation composes with another stated relation"
      (is (true? (v/ask? kb (list 'before Breakfast Mar2000) U))))))

(tu/deftest-kb a-calendar-moment-is-a-node-of-the-point-network
  ;; The point twin of a-calendar-term-is-a-node-of-the-allen-network: a stated order
  ;; between a named moment and a calendar moment composes with the calendar order
  ;; between two calendar moments.  The instant network orders the calendar moments it
  ;; mentions by their fields (vaelii.impl.timepoint), as the interval network orders the
  ;; calendar terms it mentions.
  (v/add-reasoner kb :point :calendar)
  (tu/with-terms [Breakfast]
    (v/assert kb (list 'instantBefore Breakfast '(InstantFn 2000 1 1 0 0 0)) U)
    (testing "control: the clock orders the two calendar moments"
      (is (true? (v/ask? kb '(instantBefore (InstantFn 2000 1 1 0 0 0) (InstantFn 2000 3 1 0 0 0)) U))))
    (testing "a stated order composes with the calendar order"
      (is (true? (v/ask? kb (list 'instantBefore Breakfast '(InstantFn 2000 3 1 0 0 0)) U))))))

(tu/deftest-kb a-conjunction-that-binds-the-calendar-term-elsewhere-answers
  ;; docs/time.md, "Cost, and what it claims": the clock costs the open `during` literal at
  ;; `provers/deferred-est`, so the planner runs `holiday` first.  The clock answers no open
  ;; end (calendar_test.clj's
  ;; an-open-end-answers-nothing-rather-than-enumerating-the-calendar).
  (v/add-reasoner kb :calendar)
  (tu/with-terms [holiday]
    (v/assert kb (list holiday '(MonthFn 2000 3)) U)
    (testing "control: the ground question answers"
      (is (true? (v/ask? kb '(during (MonthFn 2000 3) (YearFn 2000)) U))))
    (testing "the conjunction binds ?m from the stored fact and the clock answers the rest"
      (is (= [{'?m '(MonthFn 2000 3)}]
             (v/query kb [(list holiday '?m) '(during ?m (YearFn 2000))] U {:max-depth 1}))))))

(tu/deftest-kb a-conjunction-over-a-named-month-binds-it-from-the-stored-fact
  ;; The reified twin of a-conjunction-that-binds-the-calendar-term-elsewhere-answers: the
  ;; month and the year are named and their relation is stated, so no clock is asked.
  (tu/with-terms [holiday Mar2000 Y2000]
    (times! kb [Mar2000 Y2000] [] ['during Mar2000 Y2000])
    (v/assert kb (list holiday Mar2000) U)
    (testing "control: the ground question answers"
      (is (true? (v/ask? kb (list 'during Mar2000 Y2000) U))))
    (testing "the conjunction binds ?m from the stored fact and answers the rest"
      (is (= [{'?m Mar2000}]
             (v/query kb [(list holiday '?m) (list 'during '?m Y2000)] U {:max-depth 1}))))))

(tu/deftest-kb a-conjunction-that-binds-the-calendar-moment-elsewhere-answers
  ;; The point twin of a-conjunction-that-binds-the-calendar-term-elsewhere-answers: the
  ;; stored fact names a moment, and the literal the clock answers orders it.
  (v/add-reasoner kb :calendar)
  (tu/with-terms [holiday]
    (v/assert kb (list holiday '(InstantFn 2000 3 1 12 0 0)) U)
    (testing "control: the ground question answers"
      (is (true? (v/ask? kb '(instantBefore (InstantFn 2000 3 1 12 0 0) (InstantFn 2001 1 1 0 0 0)) U))))
    (testing "the conjunction binds ?t from the stored fact and the clock answers the rest"
      (is (= [{'?t '(InstantFn 2000 3 1 12 0 0)}]
             (v/query kb [(list holiday '?t) '(instantBefore ?t (InstantFn 2001 1 1 0 0 0))] U {:max-depth 1}))))))

(tu/deftest-kb a-forward-rule-fires-on-a-clock-answer
  ;; docs/time.md, "Answered, never stored": the clock's answer rests on the time
  ;; vocabulary's declaration, so the forward join keeps it and the firing names it.
  (v/add-reasoner kb :calendar)
  (tu/with-terms [CxCal holiday holidayIn2000]
    (v/assert kb (list 'genlCx CxCal U) U)
    (v/assert kb (list holiday '(MonthFn 2000 3)) CxCal)
    (v/assert-rule kb [(list holiday '?m) '(subintervalOf ?m (YearFn 2000))]
                   (list holidayIn2000 '?m) CxCal {:direction :forward})
    (testing "a forward rule whose antecedent only the clock answers fires"
      (is (= [(list holidayIn2000 '(MonthFn 2000 3))]
             (map :sentence (v/sentexes-matching kb (list holidayIn2000 '?m) CxCal)))))))

(tu/deftest-kb a-forward-rule-fires-on-a-stated-subinterval
  ;; The reified twin of a-forward-rule-fires-on-a-clock-answer: the antecedent the clock
  ;; would answer is a stated subintervalOf between two named intervals, which the
  ;; forward join matches.
  (tu/with-terms [CxCal holiday holidayIn2000 Mar2000 Y2000]
    (v/assert kb (list 'genlCx CxCal U) U)
    (times! kb [Mar2000 Y2000] [] ['subintervalOf Mar2000 Y2000])
    (v/assert kb (list holiday Mar2000) CxCal)
    (v/assert-rule kb [(list holiday '?m) (list 'subintervalOf '?m Y2000)]
                   (list holidayIn2000 '?m) CxCal {:direction :forward})
    (testing "a forward rule whose antecedent a stated fact answers fires"
      (is (= [(list holidayIn2000 Mar2000)]
             (map :sentence (v/sentexes-matching kb (list holidayIn2000 '?m) CxCal)))))))

(tu/deftest-kb a-forward-rule-fires-on-a-clock-answer-about-moments
  ;; The point twin of a-forward-rule-fires-on-a-clock-answer: the antecedent only the
  ;; clock answers orders two moments rather than nesting two intervals.
  (v/add-reasoner kb :calendar)
  (tu/with-terms [CxCal holiday holidayBefore2001]
    (v/assert kb (list 'genlCx CxCal U) U)
    (v/assert kb (list holiday '(InstantFn 2000 3 1 12 0 0)) CxCal)
    (v/assert-rule kb [(list holiday '?t) '(instantBefore ?t (InstantFn 2001 1 1 0 0 0))]
                   (list holidayBefore2001 '?t) CxCal {:direction :forward})
    (testing "a forward rule whose antecedent only the clock answers fires"
      (is (= [(list holidayBefore2001 '(InstantFn 2000 3 1 12 0 0))]
             (map :sentence (v/sentexes-matching kb (list holidayBefore2001 '?t) CxCal)))))))

(tu/deftest-kb metric-gap-and-length-for-calendar-terms
  ;; docs/duration.md: a calendar term's length is the seconds between its bounds.  2000
  ;; is a leap year: 366 days of 86400 seconds.
  (v/add-reasoner kb :calendar :metric-time :duration)
  (doseq [s ['(dimensionOf Second Duration) '(dimensionOf Hour Duration)
             '(conversionFactor Second Second 1) '(conversionFactor Hour Second 3600)]]
    (v/assert kb s U))
  (tu/with-terms [P Q R]
    (v/assert kb (list 'temporalDistance P Q '(QuantityFn 1 Hour)) U)
    (v/assert kb (list 'temporalDistance Q R '(QuantityFn 1 Hour)) U)
    (testing "control: two stated gaps between named moments compose"
      (is (= [{'?d '(QuantityFn 7200 Second)}]
             (v/ask kb (list 'temporalDistance P R '?d) U)))))
  (testing "the gap between two computed moments an hour apart"
    (is (= [{'?d '(QuantityFn 3600 Second)}]
           (v/ask kb '(temporalDistance (InstantFn 2000 1 1 0 0 0)
                                        (InstantFn 2000 1 1 1 0 0) ?d) U))))
  (testing "the length of a calendar year"
    (is (= [{'?d '(QuantityFn 31622400 Second)}]
           (v/ask kb '(totalDuration (list (YearFn 2000)) ?d) U)))))

;; =========================================================================
;; Time zones
;; =========================================================================
;; A `DatetimeFn` string with a UTC offset or `Z`, and a `ZonedDatetimeFn` time in a named
;; zone, name an absolute interval; `InstantFn` is a wall-clock moment in no zone, and a
;; time in no zone is not ordered against an absolute one (docs/time.md, "Absolute time").
;; The tests below ask for the classic cases: one moment in two offsets, the offset form
;; against `Z`, a day boundary that moves with the offset, ordering across offsets, and a
;; named zone's daylight-saving gap and repeated hour.

(tu/deftest-kb one-moment-written-in-two-offsets-is-one-moment
  ;; 13:00 at UTC-07:00 and 01:30 the next day at UTC+05:30 are both 20:00 UTC.  The same
  ;; wall-clock time at two offsets is two moments.  The control is the zoneless
  ;; spelling, which the calendar already places.
  (v/add-reasoner kb :point :calendar)
  (testing "control: a zoneless minute's start is the InstantFn moment of the same fields"
    (is (true? (v/ask? kb '(instantEqual (StartFn (DatetimeFn "2000-01-15T20:00")) (InstantFn 2000 1 15 20 0 0)) U))))
  (testing "13:00-07:00 and 01:30+05:30 the next day start at one moment and are one interval"
    (is (true? (v/ask? kb '(instantEqual (StartFn (DatetimeFn "2000-01-15T13:00-07:00"))
                                         (StartFn (DatetimeFn "2000-01-16T01:30+05:30"))) U)))
    (is (true? (v/ask? kb '(intervalEqual (DatetimeFn "2000-01-15T13:00-07:00")
                                          (DatetimeFn "2000-01-16T01:30+05:30")) U))))
  (testing "and 13:00 at two offsets is two moments"
    (is (= :false (verdict kb '(instantEqual (StartFn (DatetimeFn "2000-01-15T13:00-07:00"))
                                             (StartFn (DatetimeFn "2000-01-15T13:00+05:30"))) U)))))

(tu/deftest-kb the-iso-offset-form-and-the-z-form-name-one-moment
  ;; ISO 8601's two spellings of an absolute moment: …T13:00-07:00 is …T20:00Z, and +00:00
  ;; is Z.
  (v/add-reasoner kb :point :calendar)
  (testing "13:00-07:00 is 20:00Z"
    (is (true? (v/ask? kb '(intervalEqual (DatetimeFn "2000-01-15T13:00-07:00")
                                          (DatetimeFn "2000-01-15T20:00Z")) U))))
  (testing "20:00+00:00 is 20:00Z"
    (is (true? (v/ask? kb '(intervalEqual (DatetimeFn "2000-01-15T20:00+00:00")
                                          (DatetimeFn "2000-01-15T20:00Z")) U))))
  (testing "and 13:00Z is not 13:00-07:00"
    (is (= :false (verdict kb '(intervalEqual (DatetimeFn "2000-01-15T13:00Z")
                                              (DatetimeFn "2000-01-15T13:00-07:00")) U)))))

(tu/deftest-kb the-day-a-moment-falls-on-depends-on-the-offset
  ;; 21:00 on 31 December 1999 at UTC-08:00 is 05:00 on 1 January 2000 UTC: one hour, on
  ;; the last day of 1999 at one offset and the first day of 2000 at the other.  A day at
  ;; an offset is written as the range of its first and last hours there.  A zoneless
  ;; date names a wall-clock day in no zone, so where an absolute moment falls against it
  ;; is unknown rather than read as UTC.
  (v/add-reasoner kb :point :calendar)
  (let [hour      '(DatetimeFn "1999-12-31T21-08:00")
        utc-jan1  '(DatetimeRangeFn "2000-01-01T00Z" "2000-01-01T23Z")
        utc-dec31 '(DatetimeRangeFn "1999-12-31T00Z" "1999-12-31T23Z")
        pst-dec31 '(DatetimeRangeFn "1999-12-31T00-08:00" "1999-12-31T23-08:00")]
    (testing "the hour is 05:00 UTC on 1 January"
      (is (true? (v/ask? kb (list 'intervalEqual hour '(DatetimeFn "2000-01-01T05Z")) U))))
    (testing "it falls on 1 January in UTC and on 31 December at UTC-08:00"
      (is (true? (v/ask? kb (list 'subintervalOf hour utc-jan1) U)))
      (is (true? (v/ask? kb (list 'subintervalOf hour pst-dec31) U))))
    (testing "and not on 31 December in UTC"
      (is (= :false (verdict kb (list 'subintervalOf hour utc-dec31) U))))
    (testing "against a zoneless 1 January it is unknown, not read as UTC"
      (is (= :unknown (verdict kb (list 'subintervalOf hour '(DatetimeFn "2000-01-01")) U))))))

(tu/deftest-kb moments-at-different-offsets-are-ordered-by-the-moment-not-the-wall-clock
  ;; 13:00 at UTC+01:00 is 12:00 UTC, so it is before 12:30 UTC though its wall-clock
  ;; reading is later.
  (v/add-reasoner kb :allen :point :calendar)
  (let [paris  '(DatetimeFn "2000-01-15T13:00+01:00")
        london '(DatetimeFn "2000-01-15T12:30Z")]
    (testing "13:00+01:00 is before 12:30Z"
      (is (true? (v/ask? kb (list 'before paris london) U)))
      (is (true? (v/ask? kb (list 'instantBefore (list 'StartFn paris) (list 'StartFn london)) U))))
    (testing "and not after it, as the wall-clock reading would have it"
      (is (= :false (verdict kb (list 'after paris london) U))))))

(tu/deftest-kb the-kb-declares-a-named-time-zone-and-a-zoned-local-time
  ;; A UTC offset fixes a moment; a named zone (Europe/London) fixes an offset only per
  ;; date, through its daylight-saving rules.  The two tests after this one need it.
  (testing "a type for a named time zone, and a constructor of a local time in one"
    (is (true? (v/ask? kb '(arg ZonedDatetimeFn 2 timezone) U)))
    (is (true? (v/ask? kb '(result ZonedDatetimeFn time_interval) U)))))

(tu/deftest-kb a-local-time-a-daylight-saving-gap-skips-names-no-moment
  ;; On 26 March 2000 London's clocks went from 01:00 GMT to 02:00 BST, so 01:30 that
  ;; night never happened there.  00:30 is 00:30 UTC and 02:30 is 01:30 UTC; 01:30 names
  ;; no moment, rather than being moved silently to either side of the gap.  This is the
  ;; ideal behaviour, and an implementation may defer the gap as an edge case.
  (v/add-reasoner kb :point :calendar)
  (let [at (fn [local] (list 'ZonedDatetimeFn local "Europe/London"))]
    (testing "the times either side of the gap are the moments their offsets give"
      (is (true? (v/ask? kb (list 'intervalEqual (at "2000-03-26T00:30") '(DatetimeFn "2000-03-26T00:30Z")) U)))
      (is (true? (v/ask? kb (list 'intervalEqual (at "2000-03-26T02:30") '(DatetimeFn "2000-03-26T01:30Z")) U))))
    (testing "and the time in the gap has no start"
      (is (empty? (v/query kb (list 'startOf (at "2000-03-26T01:30") '?i) U {:max-depth 3}))))))

(tu/deftest-kb a-local-time-a-daylight-saving-change-repeats-is-ambiguous-until-its-offset-is-given
  ;; On 29 October 2000 London's clocks went from 02:00 BST back to 01:00 GMT, so 01:30
  ;; happened twice: at 00:30 UTC and at 01:30 UTC.  Without an offset which one is meant
  ;; is unknown, and neither is picked silently; the offset form resolves it.  This is
  ;; the ideal behaviour, and an implementation may defer the repeated hour as an edge
  ;; case.
  (v/add-reasoner kb :point :calendar)
  (let [repeated '(ZonedDatetimeFn "2000-10-29T01:30" "Europe/London")]
    (testing "the zoned local time is neither occurrence, as far as the KB knows"
      (is (= :unknown (verdict kb (list 'intervalEqual repeated '(DatetimeFn "2000-10-29T00:30Z")) U)))
      (is (= :unknown (verdict kb (list 'intervalEqual repeated '(DatetimeFn "2000-10-29T01:30Z")) U))))
    (testing "the offset form names one occurrence each"
      (is (true? (v/ask? kb '(intervalEqual (DatetimeFn "2000-10-29T01:30+01:00") (DatetimeFn "2000-10-29T00:30Z")) U)))
      (is (true? (v/ask? kb '(intervalEqual (DatetimeFn "2000-10-29T01:30+00:00") (DatetimeFn "2000-10-29T01:30Z")) U))))))

;; =========================================================================
;; Resolution — the shortest time a term can name
;; =========================================================================
;; A DatetimeFn string names an interval down to a nanosecond: a fractional second of k
;; digits is an interval of 10^-k s. InstantFn names a whole second, so the clock gives a
;; sub-second term no InstantFn bound, and a moment between two seconds is a point of a
;; sub-second term. The first test asserts where InstantFn stops, and the tests after it
;; order the millisecond and the microsecond.

(tu/deftest-kb an-instantfn-moment-is-a-whole-second-and-bounds-no-sub-second-term
  ;; InstantFn takes six fields, so the clock names no bound of a sub-second term.
  (v/add-reasoner kb :calendar)
  (testing "a DatetimeFn to the second begins at that second and ends at the next"
    (is (= [{'?i '(InstantFn 2000 1 15 13 0 0)}] (v/ask kb '(startOf (DatetimeFn "2000-01-15T13:00:00") ?i) U)))
    (is (= [{'?i '(InstantFn 2000 1 15 13 0 1)}] (v/ask kb '(endOf (DatetimeFn "2000-01-15T13:00:00") ?i) U))))
  (testing "a string with a fraction of a second has no InstantFn bound"
    (is (empty? (v/ask kb '(startOf (DatetimeFn "2000-01-15T13:00:00.123") ?i) U))))
  (testing "and an InstantFn with a seventh field or a fractional second is no moment the clock orders"
    (is (not (v/ask? kb '(instantBefore (InstantFn 2000 1 15 13 0 0) (InstantFn 2000 1 15 13 0 0 500)) U)))
    (is (not (v/ask? kb '(instantBefore (InstantFn 2000 1 15 13 0 0) (InstantFn 2000 1 15 13 0 0.5)) U)))))

(tu/deftest-kb a-millisecond-is-an-interval-inside-its-second
  ;; "2000-01-15T13:00:00.123" names one millisecond, inside the second 13:00:00 and not
  ;; the next, and a slice keyed by it sees a slice keyed by its second.
  (declare-cxtimefn! kb)
  (v/add-reasoner kb :calendar)
  (let [ms  '(DatetimeFn "2000-01-15T13:00:00.123")
        sec '(DatetimeFn "2000-01-15T13:00:00")]
    (testing "control: a second is inside its minute"
      (is (true? (v/ask? kb (list 'subintervalOf sec '(DatetimeFn "2000-01-15T13:00")) U))))
    (testing "the millisecond is inside its second and not the next"
      (is (true? (v/ask? kb (list 'subintervalOf ms sec) U)))
      (is (not (v/ask? kb (list 'subintervalOf ms '(DatetimeFn "2000-01-15T13:00:01")) U))))
    (testing "and it is one millisecond long"
      (is (true? (v/ask? kb (list 'meets ms '(DatetimeFn "2000-01-15T13:00:00.124")) U))))
    (tu/with-terms [p q]
      (v/assert kb (list p) (slice sec))
      (v/assert kb (list q) (slice ms))
      (testing "a fact in the second's slice is visible from the millisecond's"
        (is (true? (v/ask? kb (list p) (slice ms))))))))

(tu/deftest-kb two-moments-a-millisecond-apart-are-ordered
  ;; The starts of two consecutive milliseconds are two moments, the first before the
  ;; second.
  (v/add-reasoner kb :point :calendar)
  (testing "control: the starts of two consecutive seconds are ordered"
    (is (true? (v/ask? kb '(instantBefore (StartFn (DatetimeFn "2000-01-15T13:00:00"))
                                          (StartFn (DatetimeFn "2000-01-15T13:00:01"))) U))))
  (testing "the starts of two consecutive milliseconds are ordered, and are not one moment"
    (is (true? (v/ask? kb '(instantBefore (StartFn (DatetimeFn "2000-01-15T13:00:00.123"))
                                          (StartFn (DatetimeFn "2000-01-15T13:00:00.124"))) U)))
    (is (= :false (verdict kb '(instantEqual (StartFn (DatetimeFn "2000-01-15T13:00:00.123"))
                                             (StartFn (DatetimeFn "2000-01-15T13:00:00.124"))) U)))))

(tu/deftest-kb a-microsecond-is-an-interval-inside-its-millisecond
  ;; "2000-01-15T13:00:00.123456" names one microsecond, inside the millisecond .123 and
  ;; so inside the second.
  (declare-cxtimefn! kb)
  (v/add-reasoner kb :calendar)
  (let [us '(DatetimeFn "2000-01-15T13:00:00.123456")
        ms '(DatetimeFn "2000-01-15T13:00:00.123")]
    (testing "the microsecond is inside its millisecond and its second, and not the next millisecond"
      (is (true? (v/ask? kb (list 'subintervalOf us ms) U)))
      (is (true? (v/ask? kb (list 'subintervalOf us '(DatetimeFn "2000-01-15T13:00:00")) U)))
      (is (not (v/ask? kb (list 'subintervalOf us '(DatetimeFn "2000-01-15T13:00:00.124")) U))))
    (testing "and it is one microsecond long"
      (is (true? (v/ask? kb (list 'meets us '(DatetimeFn "2000-01-15T13:00:00.123457")) U))))
    (tu/with-terms [p]
      (v/assert kb (list p) (slice ms))
      (testing "a fact in the millisecond's slice is visible from the microsecond's"
        (is (true? (v/ask? kb (list p) (slice us))))))))

(tu/deftest-kb two-moments-a-microsecond-apart-are-ordered
  ;; The starts of two consecutive microseconds are two moments, the first before the
  ;; second.
  (v/add-reasoner kb :point :calendar)
  (testing "the starts of two consecutive microseconds are ordered, and are not one moment"
    (is (true? (v/ask? kb '(instantBefore (StartFn (DatetimeFn "2000-01-15T13:00:00.123456"))
                                          (StartFn (DatetimeFn "2000-01-15T13:00:00.123457"))) U)))
    (is (= :false (verdict kb '(instantEqual (StartFn (DatetimeFn "2000-01-15T13:00:00.123456"))
                                             (StartFn (DatetimeFn "2000-01-15T13:00:00.123457"))) U)))))

