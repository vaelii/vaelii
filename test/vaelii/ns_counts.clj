;; SPDX-License-Identifier: SSPL-1.0
;; Copyright © 2026 Vaelii LLC and the Vaelii contributors.
(ns vaelii.ns-counts
  "Per-namespace assertion counts, for a suite total that moves between runs.

  `scripts/test-backends.sh` checks that every configuration ran the same number of
  assertions, because a run that quietly skipped something is indistinguishable from a green run.  When
  that check fails the next question is always *which namespace*, and the suite's own
  output cannot answer it: `lein test` prints one total for 297 namespaces.

  Bisecting the total is the obvious move and it is the wrong one.  A namespace list
  passed to `lein test` is not the set `lein test :default` discovers (304 files against
  297 namespaces here), and naming namespaces explicitly changes the order they run in —
  so a search over subsets can report a difference the whole suite does not have, or miss
  one it does.  Both happen.  Counting per namespace inside **one ordinary run** avoids
  the question entirely: same discovery, same order, same fixtures.

  Off unless `VAELII_TEST_NS_COUNTS` is true, and it changes nothing when on — the counts
  are read from `clojure.test`'s own counters, which are already being maintained.

      VAELII_TEST_NS_COUNTS=1 lein test :default 2>&1 | grep NSCOUNT > a.txt
      VAELII_TEST_NS_COUNTS=1 lein test :default 2>&1 | grep NSCOUNT > b.txt
      diff a.txt b.txt          # the namespace whose count moved

  One line per namespace, tab-separated, prefixed `NSCOUNT` so it survives a grep out of
  a log that is otherwise full of ticks and timings.

  `VAELII_TEST_VERDICTS` installs the per-test counterpart, `install-verdicts!`, which `lein
  test-red` (scripts/test-selector.sh) and CI's test history (scripts/ci-verdicts-junit.sh) read."
  (:require [clojure.test :as t]))

(defn- assertions ^long [c]
  (+ (long (:pass c 0)) (long (:fail c 0)) (long (:error c 0))))

(defn- emit!
  "Print through a writer over `System/out` rather than `*out*`: `lein test` rebinds the
  latter to capture a namespace's output, and a line written there would be buffered into
  the report instead of the log."
  [^String line]
  (doto (java.io.PrintWriter. System/out true) (.println line) (.flush)))

(defn install!
  "Wrap `clojure.test/report`'s `:end-test-ns` so each namespace prints what it ran.
  Idempotent — installing twice leaves one wrapper, since the second wraps the first and
  the first is what the second calls."
  []
  (let [orig (get-method t/report :end-test-ns)]
    (defmethod t/report :end-test-ns [m]
      (when orig (orig m))
      ;; The counter is read as-is, never diffed against the previous namespace.
      ;; Leiningen rebinds `*report-counters*` per namespace, so what is in it here is
      ;; already this namespace's own tally — diffing it against the one before produced
      ;; alternating positives and negatives that paired off to nothing, which is what
      ;; a difference of two unrelated refs looks like.
      (emit! (format "NSCOUNT\t%s\t%d"
                     (ns-name (:ns m))
                     (assertions (when t/*report-counters* @t/*report-counters*))))))
  :installed)

(defonce ^:private skipped (atom #{}))

(defonce ^:private open-vars
  ;; Each test var a verdict reporter has open, to how many of its frames are open, over
  ;; every install: `skip!` marks only these, so a run without the reporter marks nothing.
  (atom {}))

(defn- opened! [v] (swap! open-vars update v (fnil inc 0)))

(defn- closed! [v]
  (swap! open-vars (fn [m] (let [n (dec (long (get m v 0)))] (if (pos? n) (assoc m v n) (dissoc m v))))))

(defn skip!
  "Mark test var `v` skipped: its verdict reads `skip` unless it also failed.
  `vaelii.test-util/with-requirement` calls it when the requirement is not met, since a
  skipped body asserts nothing and would otherwise read `pass`.  Does nothing without a
  var, or for a var no verdict reporter has open."
  [v]
  (when (and (var? v) (contains? @open-vars v)) (swap! skipped conj v))
  nil)

(defn- tally
  "`[failures errors]` in the counters ref `c`."
  [c]
  (let [m (when c @c)] [(long (:fail m 0)) (long (:error m 0))]))

(defn- outcome
  "The verdict for a change in the counters from `[f0 e0]` to `[f1 e1]`: an error
  outranks a failure, and a skip counts only with neither."
  [[f0 e0] [f1 e1] skip?]
  (cond (> (long e1) (long e0)) "error"
        (> (long f1) (long f0)) "fail"
        skip?                   "skip"
        :else                   "pass"))

(defn- ms-since ^long [^long start]
  (quot (- (System/nanoTime) start) 1000000))

(defn install-verdicts!
  "Make each test var print `TESTVERDICT <ns/name> <outcome> <ms>`, tab-separated, and the
  run end with `TESTVERDICT-END <namespaces>` at clojure.test's `:summary`.  The outcome
  is `error`, else `fail`, else `skip` (`skip!`), else `pass`, from the counters the var
  began under, tallied to the next var or its namespace's end, so an `:each` fixture's
  failure after the body counts against that test.  The time runs from `:begin-test-var`
  to `:end-test-var`.  A failure no var carries, a `:once` fixture's, prints
  `<ns>/fixtures` with 0 ms.  A run killed before the summary prints no `TESTVERDICT-END`.

  A test can call another test var as a function, as a `deftest` var's value runs it.
  That opens a frame inside its own.  The inner var prints its line at its own
  `:end-test-var`, and the outer one keeps its time and its later assertions.  The inner
  var's assertions count toward the outer one too, since the outer test made them."
  []
  (let [begin      (get-method t/report :begin-test-var)
        end        (get-method t/report :end-test-var)
        end-ns     (get-method t/report :end-test-ns)
        summary    (get-method t/report :summary)
        frames     (atom [])                ; the open frames, outermost first
        var-in-ns? (atom false)
        nss        (atom 0)
        pop!       (fn []
                     (let [{:keys [v counters from start ms]} (peek @frames)]
                       (swap! frames pop)
                       (closed! v)
                       (let [skip? (contains? @skipped v)]
                         (swap! skipped disj v)
                         (emit! (format "TESTVERDICT\t%s\t%s\t%d" (symbol v)
                                        (outcome from (tally counters) skip?)
                                        (long (or ms (ms-since start))))))))
        ;; A frame whose var has ended stays open for its `:each` fixtures, to the next
        ;; begin; only the outermost frame can, since an inner one closes at its end.
        close-ended! #(while (:ms (peek @frames)) (pop!))
        close-all!   #(while (seq @frames) (pop!))
        fixtures!  (fn [ns counts]
                     (emit! (format "TESTVERDICT\t%s/fixtures\t%s\t0" (ns-name ns)
                                    (outcome [0 0] counts false))))]
    (defmethod t/report :begin-test-var [m]
      (close-ended!)
      (when begin (begin m))
      (let [c (tally t/*report-counters*)
            v (:var m)]
        (when-not @var-in-ns?
          (reset! var-in-ns? true)
          (when (not= [0 0] c) (fixtures! (:ns (meta v)) c)))
        (opened! v)
        (swap! frames conj {:v v :counters t/*report-counters* :from c :start (System/nanoTime)})))
    (defmethod t/report :end-test-var [m]
      (when end (end m))
      (let [top (peek @frames)]
        (when (and (= (:var m) (:v top)) (not (:ms top)))
          (swap! frames #(conj (pop %) (assoc top :ms (ms-since (:start top)))))
          (when (< 1 (count @frames)) (pop!)))))
    (defmethod t/report :end-test-ns [m]
      (let [counters t/*report-counters*
            last-c   (:counters (peek @frames))]
        (close-all!)
        (when (and (not (identical? counters last-c)) (not= [0 0] (tally counters)))
          (fixtures! (:ns m) (tally counters)))
        (reset! var-in-ns? false)
        (reset! skipped #{})
        (swap! nss inc))
      (when end-ns (end-ns m)))
    (defmethod t/report :summary [m]
      (close-all!)
      (when summary (summary m))
      (emit! (format "TESTVERDICT-END\t%d" @nss))))
  :installed)

(defonce ^:private repeats (atom nil))

(defn install-repeat!
  "Wrap `clojure.test/test-ns` so it runs each namespace `n` times in a row, fixtures
  included, and answers the sum of the runs' counters.  A second install sets `n` and
  keeps the one wrapper.  Each run reports its own `:begin-test-ns`, so `lein test`
  prints a `lein test <ns>` line per run and `scripts/lib/ns-timings.sh` reads a row per
  run."
  [n]
  (when-not (first (reset-vals! repeats n))
    (alter-var-root #'t/test-ns
                    (fn [test-ns]
                      (fn [ns] (reduce (fn [acc _] (merge-with + acc (test-ns ns))) {} (range @repeats))))))
  :installed)
