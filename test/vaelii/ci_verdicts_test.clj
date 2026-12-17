;; SPDX-License-Identifier: SSPL-1.0
;; Copyright © 2026 Vaelii LLC and the Vaelii contributors.
(ns vaelii.ci-verdicts-test
  "`scripts/ci-verdicts-junit.sh`: a leg's shard verdict files become one JUnit report and
  a `full` or `partial` mark for `greenshift ingest`.

  Each guard has a case where every other condition reads full: a missing
  `TESTVERDICT-END` line, a nonzero exit with no failure or error recorded, a missing
  shard file.  The control case, the first case's passes with the sentinel and exit 0,
  reads full, so a converter that marks every all-pass run partial fails it."
  (:require [clojure.java.io :as io]
            [clojure.java.shell :as shell]
            [clojure.string :as str]
            [clojure.test :refer [deftest is testing]]
            [clojure.xml :as xml]
            [vaelii.test-util :as tu])
  (:import [java.io File]
           [java.nio.file Files]
           [java.nio.file.attribute FileAttribute]))

(defn- passes
  "`n` passing verdict lines in namespace `ns`, one var each, `t-0` up."
  ([n] (passes "t.a-test" n))
  ([ns n] (for [i (range n)] (str "TESTVERDICT\t" ns "/t-" i "\tpass\t" (inc i)))))

(def ^:private end
  "The reporter's sentinel, printed after the last namespace."
  "TESTVERDICT-END\t1")

(defn- trailer
  "The line the suite step appends: lein's exit status, the shard and the shard count."
  [rc shard of]
  (str "TESTVERDICT-EXIT\t" rc "\t" shard "\t" of))

(defn- convert
  "Run the converter for leg `memory` over `files`, a map of shard number to lines, in
  a shard count of `of`.  Answers the exit status, the mark on stdout, stderr and the
  parsed report (nil when none was written)."
  [of files]
  (let [dir (.toFile (Files/createTempDirectory "vaelii-ci-verdicts-" (into-array FileAttribute [])))
        report (io/file dir "junit.xml")]
    (try (doseq [[shard lines] files]
           (spit (io/file dir (str "verdicts-memory-" shard ".tsv"))
                 (str (str/join "\n" (concat lines [(trailer (:rc (meta lines) 0) shard of)])) "\n")))
         (let [{:keys [exit out err]} (shell/sh tu/bash (tu/posix-path "scripts/ci-verdicts-junit.sh")
                                                "memory" (tu/posix-path dir) (tu/posix-path report))]
           {:exit exit
            :mark (str/trim out)
            :err  err
            :xml  (when (.exists report) (xml/parse report))})
         (finally (doseq [^File x (reverse (file-seq dir))] (.delete x))))))

(defn- exits
  "`lines` as a shard whose `lein test` exited `rc`."
  [rc lines]
  (with-meta (vec lines) {:rc rc}))

(defn- cases
  "Every `<testcase>` of a parsed report, as `[suite name outcome seconds]`."
  [report]
  (for [suite (:content report)
        tc    (:content suite)]
    [(get-in suite [:attrs :name]) (get-in tc [:attrs :name])
     (or (some-> tc :content first :tag name) "pass")
     (get-in tc [:attrs :time])]))

(defmacro ^:private with-bash [& body]
  `(tu/with-requirement @tu/host-bash? "the bash on PATH is WSL's, which sees neither this checkout nor the scratch directory"
     ~@body))

(deftest a-run-with-no-sentinel-is-partial
  (with-bash
    (let [{:keys [exit mark err xml]} (convert 1 {1 (exits 0 (passes 99))})]
      (is (= 0 exit) err)
      (is (= "partial" mark))
      (is (str/includes? err "no TESTVERDICT-END line") err)
      (is (= 99 (count (cases xml))) "the verdicts it has are still reported"))))

(deftest a-nonzero-exit-with-no-failure-recorded-is-partial
  (with-bash
    (let [{:keys [exit mark err]} (convert 1 {1 (exits 1 (concat (passes 100) [end]))})]
      (is (= 0 exit) err)
      (is (= "partial" mark))
      (is (str/includes? err "exited 1 with no failure or error recorded") err))))

(deftest a-failing-run-is-full-only-with-its-sentinel
  (with-bash
    (let [failing (concat (passes 98) ["TESTVERDICT\tt.a-test/broken\tfail\t7"])]
      (testing "with the sentinel"
        (let [{:keys [exit mark err xml]} (convert 1 {1 (exits 1 (concat failing [end]))})]
          (is (= 0 exit) err)
          (is (= "full" mark) err)
          (is (= [["t.a-test" "broken" "failure" "0.007"]]
                 (filter #(= "broken" (second %)) (cases xml))))
          (is (= "1" (get-in (first (:content xml)) [:attrs :failures])))))
      (testing "without it"
        (let [{:keys [mark err]} (convert 1 {1 (exits 1 failing)})]
          (is (= "partial" mark))
          (is (str/includes? err "no TESTVERDICT-END line") err))))))

(deftest a-complete-green-run-is-full
  (with-bash
    (let [{:keys [exit mark err xml]} (convert 1 {1 (exits 0 (concat (passes 99) [end]))})]
      (is (= 0 exit) err)
      (is (= "full" mark) err)
      (is (= "" err))
      (is (= 99 (count (cases xml)))))))

(deftest a-missing-shard-is-partial
  (with-bash
    (let [shard (fn [ns] (exits 0 (concat (passes ns 3) [end])))]
      (testing "shard 2 of 2 wrote no file"
        (let [{:keys [mark err]} (convert 2 {1 (shard "t.a-test")})]
          (is (= "partial" mark))
          (is (str/includes? err "shard 2 of 2 has no verdict file") err)))
      (testing "both shards"
        (let [{:keys [mark err xml]} (convert 2 {1 (shard "t.a-test") 2 (shard "t.b-test")})]
          (is (= "full" mark) err)
          (is (= ["t.a-test" "t.b-test"] (map #(get-in % [:attrs :name]) (:content xml)))))))))

(deftest a-file-with-no-exit-status-is-partial
  (with-bash
    (let [dir (.toFile (Files/createTempDirectory "vaelii-ci-verdicts-" (into-array FileAttribute [])))
          report (io/file dir "junit.xml")]
      (try (spit (io/file dir "verdicts-memory-1.tsv") (str (str/join "\n" (concat (passes 2) [end])) "\n"))
           (let [{:keys [exit out err]} (shell/sh tu/bash (tu/posix-path "scripts/ci-verdicts-junit.sh")
                                                  "memory" (tu/posix-path dir) (tu/posix-path report))]
             (is (= 0 exit) err)
             (is (= "partial" (str/trim out)))
             (is (str/includes? err "no TESTVERDICT-EXIT line") err))
           (finally (doseq [^File x (reverse (file-seq dir))] (.delete x)))))))

(deftest a-leg-with-no-verdict-file-writes-no-report
  (with-bash
    (let [{:keys [exit mark xml]} (convert 1 {})]
      (is (= 3 exit))
      (is (= "" mark))
      (is (nil? xml)))))

(deftest the-report-has-a-suite-per-namespace-and-a-case-per-verdict
  (with-bash
    (let [lines ["TESTVERDICT\tt.a-test/ok\tpass\t1500"
                 "TESTVERDICT\tt.b-test/fixtures\terror\t0"
                 "TESTVERDICT\tt.a-test/->x<y>&z\tfail\t2"
                 "TESTVERDICT\tt.a-test/boom\terror\t3"
                 "TESTVERDICT\tt.a-test/later\tskip\t0"
                 end]
          {:keys [mark err xml]} (convert 1 {1 (exits 1 lines)})
          [a b] (:content xml)]
      (is (= "full" mark) err)
      (is (= :testsuites (:tag xml)))
      (is (= [["t.a-test" "ok" "pass" "1.500"]
              ["t.a-test" "->x<y>&z" "failure" "0.002"]
              ["t.a-test" "boom" "error" "0.003"]
              ["t.a-test" "later" "skipped" "0.000"]
              ["t.b-test" "fixtures" "error" "0.000"]]
             (cases xml))
          "the names round-trip through the XML escapes")
      (is (= {:name "t.a-test" :tests "4" :failures "1" :errors "1" :skipped "1" :time "1.505"}
             (:attrs a)))
      (is (= {:name "t.b-test" :tests "1" :failures "0" :errors "1" :skipped "0" :time "0.000"}
             (:attrs b)))
      (is (every? #(= (get-in % [:attrs :classname]) (get-in a [:attrs :name])) (:content a))))))

(deftest a-test-in-several-shards-is-one-case-with-its-worst-outcome-and-median-time
  (with-bash
    (let [shard (fn [outcome ms & more]
                  (exits (if (#{"fail"} outcome) 1 0)
                         (concat [(str "TESTVERDICT\tt.s-test/shared\t" outcome "\t" ms)]
                                 more [end])))
          {:keys [mark err xml]} (convert 3 {1 (shard "pass" 21000 "TESTVERDICT\tt.a-test/one\tpass\t5")
                                             2 (shard "fail" 33000)
                                             3 (shard "pass" 25000)})
          [s a] (:content xml)]
      (is (= "full" mark) err)
      (is (= [["t.s-test" "shared" "failure" "25.000"] ["t.a-test" "one" "pass" "0.005"]]
             (cases xml))
          "the failure wins over the passes, and the time is the middle run's, not the sum")
      (is (= {:name "t.s-test" :tests "1" :failures "1" :errors "0" :skipped "0" :time "25.000"}
             (:attrs s)))
      (is (= "1" (get-in a [:attrs :tests])))
      (testing "an even count takes the lower of the two middle times; a pass outranks a skip"
        (let [{:keys [xml]} (convert 2 {1 (shard "skip" 40) 2 (shard "pass" 60)})]
          (is (= [["t.s-test" "shared" "pass" "0.040"]] (cases xml))))))))

(deftest a-file-with-no-exit-status-still-claims-its-shard
  (with-bash
    (let [dir (.toFile (Files/createTempDirectory "vaelii-ci-verdicts-" (into-array FileAttribute [])))
          report (io/file dir "junit.xml")]
      (try (spit (io/file dir "verdicts-memory-1.tsv")
                 (str (str/join "\n" (concat (passes 2) [end (trailer 0 1 2)])) "\n"))
           (spit (io/file dir "verdicts-memory-2.tsv") (str (str/join "\n" (passes "t.b-test" 2)) "\n"))
           (let [{:keys [out err]} (shell/sh tu/bash (tu/posix-path "scripts/ci-verdicts-junit.sh")
                                             "memory" (tu/posix-path dir) (tu/posix-path report))]
             (is (= "partial" (str/trim out)))
             (is (str/includes? err "verdicts-memory-2.tsv has no TESTVERDICT-EXIT line") err)
             (is (not (str/includes? err "has no verdict file")) err))
           (finally (doseq [^File x (reverse (file-seq dir))] (.delete x)))))))
