;; SPDX-License-Identifier: SSPL-1.0
;; Copyright © 2026 Vaelii LLC and the Vaelii contributors.
(ns vaelii.ns-counts-test
  "`vaelii.ns-counts/install-verdicts!`: one `TESTVERDICT` line per test var, with its
  outcome and its time, a `fixtures` line for a namespace whose fixtures failed outside
  any test, and a `TESTVERDICT-END` line once the run is over.

  The runs here are real `clojure.test` runs of namespaces made for the test, under a
  fresh `report` multimethod, so the suite's own report is untouched.  A `:once`
  fixture's exception reaches the reporter the way `lein test` reports it, as an error
  under counters of its own, and the last two tests send those events by hand."
  (:require [clojure.string :as str]
            [clojure.test :as t :refer [deftest is testing]]
            [vaelii.ns-counts :as ns-counts]
            [vaelii.test-util :as tu])
  (:import [java.io ByteArrayOutputStream PrintStream]))

(defn- fresh-report
  "A `report` multimethod that counts each assertion as `clojure.test`'s own does and
  prints nothing: under `lein test` the var holds leiningen's hook around the suite's
  own one."
  []
  (let [count! (fn [m] (t/inc-report-counter (:type m)))]
    (doto (clojure.lang.MultiFn. "report" :type :default #'clojure.core/global-hierarchy)
      (.addMethod :default (fn [_]))
      (.addMethod :pass count!)
      (.addMethod :fail count!)
      (.addMethod :error count!))))

(defn- run
  "Run `f` under a fresh `report`, with the verdict reporter installed when `verdicts?`.
  Answers what `f` answered and the `TESTVERDICT` lines printed."
  [verdicts? f]
  (let [buf    (ByteArrayOutputStream.)
        stdout System/out]
    (try (System/setOut (PrintStream. buf true))
         (with-redefs [t/report (fresh-report)]
           (when verdicts? (ns-counts/install-verdicts!))
           (binding [t/*report-counters* (ref t/*initial-report-counters*)]
             (let [ret (f)]
               {:ret   ret
                :lines (filterv #(str/starts-with? % "TESTVERDICT") (str/split-lines (str buf)))})))
         (finally (System/setOut stdout)))))

(defn- make-ns!
  "A fresh namespace `sym` holding a test var per entry of `tests`, name to body, and
  `fixtures` as its `:each` fixtures."
  [sym tests & {:keys [each]}]
  (remove-ns sym)
  (let [n (create-ns sym)]
    (doseq [[nm body] tests]
      (intern n (with-meta (symbol nm) {:test body :ns n :name (symbol nm)}) body))
    (when each (alter-meta! n assoc ::t/each-fixtures each))
    sym))

(def ^:private synthetic-nss
  '[vaelii.ns-counts-test.a vaelii.ns-counts-test.b vaelii.ns-counts-test.c
    vaelii.ns-counts-test.d vaelii.ns-counts-test.e])

(t/use-fixtures :each
  (fn [f]
    (try (f)
         (finally (run! remove-ns synthetic-nss)))))

(defn- pass!
  "A synthetic test var's body: reports one pass, as a passing `is` would, without an
  assertion that cannot fail (vacuous_assertion_test)."
  []
  (t/do-report {:type :pass}))

(defn- suite!
  "Two namespaces of every outcome: a pass, a timed pass, a failure, an exception, a
  skip, and a pass that an `:each` fixture fails after its body."
  []
  [(make-ns! 'vaelii.ns-counts-test.a
             {"passes"  pass!
              "sleeps"  #(do (Thread/sleep 30) (pass!))
              "fails"   #(is (= 1 2))
              "throws"  #(throw (ex-info "boom" {}))
              "skips"   #(tu/with-requirement false "not here" (is false))})
   (make-ns! 'vaelii.ns-counts-test.b
             {"after"   pass!}
             :each [(fn [f] (f) (is false "the fixture's check, after the body"))])])

(defn- fields [line] (str/split line #"\t"))

(defn- extra-nss
  "How many namespaces `run-tests` runs beyond those it is given: `vaelii.call-caps`,
  which the `:test` profile's injection appends to every call when it is loaded."
  []
  (if (find-ns 'vaelii.call-caps) 1 0))

(deftest a-run-prints-a-verdict-per-var-and-the-sentinel
  (let [nss     (suite!)
        {:keys [ret lines]} (run true #(apply t/run-tests nss))
        verdict (into {} (for [l lines :let [[tag id outcome] (fields l)] :when (= tag "TESTVERDICT")]
                           [id outcome]))]
    (is (= {"vaelii.ns-counts-test.a/passes" "pass"
            "vaelii.ns-counts-test.a/sleeps" "pass"
            "vaelii.ns-counts-test.a/fails"  "fail"
            "vaelii.ns-counts-test.a/throws" "error"
            "vaelii.ns-counts-test.a/skips"  "skip"
            "vaelii.ns-counts-test.b/after"  "fail"}
           verdict))
    (is (= 6 (:test ret)))
    (testing "each verdict is four tab-separated fields, the last whole milliseconds"
      (doseq [l (butlast lines)]
        (is (re-matches #"TESTVERDICT\t[^\t/]+/[^\t]+\t(pass|fail|error|skip)\t\d+" l) l)))
    (testing "the time runs from the var's start to its end"
      (let [ms (some (fn [l] (let [[_ id _ ms] (fields l)]
                               (when (str/ends-with? id "/sleeps") (parse-long ms))))
                     lines)]
        (is (<= 30 ms 10000) (str ms))))
    (is (= (str "TESTVERDICT-END\t" (+ 2 (extra-nss))) (peek lines))
        "the sentinel is last, with the namespace count")))

(deftest the-reporter-changes-no-outcome
  (let [nss     (suite!)
        summary #(select-keys (:ret (run % (fn [] (apply t/run-tests nss)))) [:test :pass :fail :error])
        without (summary false)]
    (is (= {:test 6 :fail 2 :error 1} (dissoc without :pass)))
    (is (= without (summary true)))
    (is (empty? (:lines (run false #(apply t/run-tests nss)))) "nothing is printed without it")))

(deftest a-once-fixture-failing-before-any-test-is-a-fixtures-line
  (let [n     (make-ns! 'vaelii.ns-counts-test.c {"never" pass!})
        lines (:lines (run true
                           (fn []
                             ;; lein's catch around `test-ns`: the fixture's exception
                             ;; under counters of its own, then the namespace's end
                             (binding [t/*report-counters* (ref t/*initial-report-counters*)
                                       t/*testing-vars*    (list (with-meta 'test {:name n :ns n}))]
                               (t/do-report {:type :error :message "Uncaught exception in test fixture"
                                             :actual (ex-info "fixture" {})})
                               (t/do-report {:type :end-test-ns :ns (the-ns n)}))
                             (t/do-report {:type :summary}))))]
    (is (= ["TESTVERDICT\tvaelii.ns-counts-test.c/fixtures\terror\t0"
            "TESTVERDICT-END\t1"]
           lines))))

(deftest a-once-fixture-throwing-after-the-tests-is-a-fixtures-line
  (let [n     (make-ns! 'vaelii.ns-counts-test.d {"ran" pass!})
        v     (ns-resolve n 'ran)
        lines (:lines (run true
                           (fn []
                             (t/do-report {:type :begin-test-var :var v})
                             (t/do-report {:type :pass})
                             (t/do-report {:type :end-test-var :var v})
                             (binding [t/*report-counters* (ref t/*initial-report-counters*)
                                       t/*testing-vars*    (list (with-meta 'test {:name n :ns n}))]
                               (t/do-report {:type :error :message "Uncaught exception in test fixture"
                                             :actual (ex-info "fixture" {})})
                               (t/do-report {:type :end-test-ns :ns (the-ns n)})))))]
    (is (= ["vaelii.ns-counts-test.d/ran\tpass" "vaelii.ns-counts-test.d/fixtures\terror"]
           (map #(str/join "\t" (subvec (fields %) 1 3)) lines))
        "the test that ran keeps its pass; the error is the fixture's")))

(deftest a-test-called-from-another-test-keeps-both-verdicts-apart
  ;; `outer` calls `inner` as a function, as a `deftest` var's value runs it, then fails
  ;; after the call: the failure and the time after the call are `outer`'s.
  (let [inner (promise)
        n     (make-ns! 'vaelii.ns-counts-test.e
                        {"inner" pass!
                         "outer" #(do (@@inner) (Thread/sleep 30) (is (= 1 2)))})
        _     (deliver inner (ns-resolve n 'inner))
        _     (alter-var-root @inner (constantly #(t/test-var @inner)))
        lines (:lines (run true #(t/run-tests n)))
        ids   (for [l lines :let [[tag id outcome ms] (fields l)] :when (= tag "TESTVERDICT")]
                [id outcome (parse-long ms)])
        outer (filter #(= "vaelii.ns-counts-test.e/outer" (first %)) ids)]
    (is (= 1 (count outer)) (pr-str ids))
    (is (= "fail" (second (first outer))) (pr-str ids))
    (is (<= 30 (nth (first outer) 2) 10000) (pr-str ids))
    (is (= [["vaelii.ns-counts-test.e/inner" "pass"] ["vaelii.ns-counts-test.e/inner" "pass"]]
           (for [[id outcome] ids :when (str/ends-with? id "/inner")] [id outcome]))
        "inner reports once for its own run and once for the call, and passes both times")))

(deftest skip-marks-nothing-without-the-reporter
  (try (ns-counts/skip! #'inc)
       (is (not (contains? @@#'ns-counts/skipped #'inc))
           "no verdict reporter has #'inc open, so nothing would clear the mark")
       (finally (swap! @#'ns-counts/skipped disj #'inc))))
