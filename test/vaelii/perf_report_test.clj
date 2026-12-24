;; SPDX-License-Identifier: SSPL-1.0
;; Copyright © 2026 Vaelii LLC and the Vaelii contributors.
(ns vaelii.perf-report-test
  "A red perf stage of `scripts/gate.sh` reports the checks over their bound, not the
  last 40 lines of the run's log.

  scripts/gate.sh runs from a copy in a scratch directory with a `lein` on `PATH` that prints a
  canned perf report and exits 1.  The report lists the failing check first and a passing
  check last, so the log's tail ends on the passing check and the settle-hour table."
  (:require [clojure.java.io :as io]
            [clojure.java.shell :as shell]
            [clojure.string :as str]
            [clojure.test :refer [deftest is]]
            [vaelii.test-util :as tu]))

(def ^:private failing-report
  "A failing check, an unmet check and a passing check, in plan order, with the verdict
  line the harness prints after the report."
  (str "\n"
       "vaelii performance checks — 3 check(s), tolerance 1.00x\n\n"
       "perf-plan 3 1 slow-check unmet-check last-check\n"
       "perf-progress 1/3 slow-check fail 2.10 2.00 5\n"
       "perf-progress 2/3 unmet-check unmet 0.74 1.50 4\n"
       "perf-progress 3/3 last-check pass 1.10 2.00 3\n"
       "  slow-check           FAIL — over the bound once, run again at the end\n"
       "    a claim about the slow check\n"
       "    n=256       0.125 ms/op        n=4096      0.262 ms/op\n"
       "    growth 2.10x  (bound 2.00x)\n\n"
       "  unmet-check          UNMET — over the bound, marked :unmet, not failed\n"
       "    a claim about the unmet check\n"
       "    n=64        5.584 ms/op        n=1024      4.148 ms/op\n"
       "    growth 0.74x  (bound 1.50x)\n\n"
       "  last-check           PASS\n"
       "    a claim about the last check\n"
       "    n=16        0.294 ms/op        n=256       0.441 ms/op\n"
       "    growth 1.10x  (bound 2.00x)\n\n"
       "the settle-hour settle at these readings (memory KB; each phase's budget x its reading over its bound):\n"
       "  check                                        unit       bound ms    ms/unit   minutes    budget\n"
       "  total                                                                             1.0       10.0\n\n"
       "1 of 3 checks REGRESSED: [:slow-check]\n"))

(defn- run-red-perf
  "Run `scripts/gate.sh --only perf --no-tty` in a scratch tree whose `lein` on PATH
  prints `report` and exits 1.  Answers the shell result."
  [report]
  (tu/with-tmp
    (fn [root]
      (let [dir (io/file root)]
        (doseq [[path text] {"scripts/gate.sh" (slurp "scripts/gate.sh")
                             "report.txt"      report
                             "bin/lein"        "#!/usr/bin/env bash\ncat report.txt\nexit 1\n"}]
          (io/make-parents (io/file dir path))
          (spit (io/file dir path) text))
        (doseq [^java.io.File f (file-seq (io/file "scripts/lib")) :when (.isFile f)]
          (let [dest (io/file dir "scripts/lib" (.getName f))]
            (io/make-parents dest)
            (io/copy f dest)))
        (.setExecutable (io/file dir "bin/lein") true)
        (let [base (into {} (System/getenv))
              env (assoc base
                         "PATH" (str (tu/posix-path (io/file dir "bin")) ":" (get base "PATH"))
                         "VAELII_COLOR" "never")]
          (shell/sh tu/bash "scripts/gate.sh" "--only" "perf" "--no-tty"
                    :dir dir :env env))))))

(deftest a-red-perf-stage-prints-the-failing-blocks-not-the-log-tail
  (tu/with-requirement @tu/host-bash? "the bash on PATH is WSL's, which sees neither this checkout nor the scratch directory"
    (let [{:keys [exit out err]} (run-red-perf failing-report)]
      (is (= 1 exit) err)
      (is (str/includes? out "a claim about the slow check") "the failing check's block")
      (is (str/includes? out "growth 2.10x  (bound 2.00x)") "with its readings")
      (is (str/includes? out "1 of 3 checks REGRESSED: [:slow-check]") "and the verdict line")
      (is (not (str/includes? out "last-check")) "the passing check the log's tail ends on")
      (is (not (str/includes? out "unmet-check")) "an unmet check did not fail the run")
      (is (not (str/includes? out "the settle-hour settle")) "the table the log's tail ends on"))))

(deftest a-red-perf-stage-with-no-verdict-prints-the-log-tail
  (tu/with-requirement @tu/host-bash? "the bash on PATH is WSL's, which sees neither this checkout nor the scratch directory"
    (let [{:keys [exit out err]}
          (run-red-perf (str "vaelii performance checks — 1 check(s), tolerance 1.00x\n"
                             "Exception in thread \"main\" java.lang.OutOfMemoryError: Java heap space\n"))]
      (is (= 1 exit) err)
      (is (str/includes? out "java.lang.OutOfMemoryError") "the log's tail, with no verdict to pick failing blocks by"))))

(defn- perf-frame
  "Paint perf_frame over a log holding `text` and return the shell result."
  [text]
  (tu/with-tmp
    (fn [root]
      (let [log (io/file root "perf.log")]
        (spit log text)
        (let [base (into {} (System/getenv))
              env (assoc base "VAELII_COLOR" "never")]
          (shell/sh tu/bash "-c"
                    (str ". scripts/lib/ui.sh; . scripts/lib/perf-report.sh; "
                         "ui_init 0; COLS=100; perf_frame \"$1\" 0")
                    "bash" (str log) :env env))))))

(deftest a-perf-frame-waiting-for-the-lock-names-the-holder
  (tu/with-requirement @tu/host-bash? "the bash on PATH is WSL's, which sees neither this checkout nor the scratch directory"
    (let [{:keys [exit out err]}
          (perf-frame (str "  waiting — the perf lock is held · 1m00s so far\n"
                           "  9m08s 86204 9e8d42866 session:b7bc5b35  lein perf-ab (in ~/null/vaelii-1)\n"))]
      (is (zero? exit) err)
      (is (str/includes? out "waiting for the perf lock") "the lock, not the harness, is named")
      (is (str/includes? out "held for 9m08s by lein perf-ab (in ~/null/vaelii-1) · session:b7bc5b35")
          "the holder's command, session and age")
      (is (not (str/includes? out "starting the harness")) "the boot message is not painted while waiting"))
    (let [{:keys [exit out err]} (perf-frame "  nothing yet\n")]
      (is (zero? exit) err)
      (is (str/includes? out "starting the harness") "a log with no lock wait paints the boot message"))))
