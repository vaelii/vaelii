;; SPDX-License-Identifier: SSPL-1.0
;; Copyright © 2026 Vaelii LLC and the Vaelii contributors.
(ns vaelii.ci-history-ingest-test
  "`scripts/ci-history-ingest.sh` records a CI run's shard verdicts, a store per leg. A
  red run then a green one keep the red test selected first. A run with no suite leg
  leaves the store and `select` byte-identical. Needs greenshift on PATH."
  (:require [clojure.java.io :as io]
            [clojure.java.shell :as shell]
            [clojure.string :as str]
            [clojure.test :refer [deftest is testing]]
            [vaelii.test-util :as tu])
  (:import [java.io File]
           [java.nio.file Files]
           [java.nio.file.attribute FileAttribute]))

(def ^:private greenshift
  "The greenshift executable on PATH, or nil."
  (delay (when @tu/host-bash?
           (not-empty (str/trim (:out (shell/sh tu/bash "-c" "command -v greenshift || true")))))))

(defmacro ^:private with-greenshift [& body]
  `(tu/with-requirement (and @tu/host-bash? @greenshift)
     "no greenshift executable on PATH, or the bash on PATH sees neither this checkout nor the scratch directory"
     ~@body))

(defn- temp-dir ^File [prefix]
  (.toFile (Files/createTempDirectory prefix (into-array FileAttribute []))))

(defn- delete-tree [^File dir]
  (doseq [^File x (reverse (file-seq dir))] (.delete x)))

(def ^:private end "TESTVERDICT-END\t1")

(defn- shard
  "A one-shard leg's verdict file: three passing tests, `t.a-test/broken` with `outcome`,
  the sentinel unless `:no-end`, and the step's exit line."
  [outcome & {:keys [no-end]}]
  (str (str/join "\n"
                 (concat (for [i (range 3)] (str "TESTVERDICT\tt.a-test/t-" i "\tpass\t" (inc i)))
                         [(str "TESTVERDICT\tt.a-test/broken\t" outcome "\t7")]
                         (when-not no-end [end])
                         [(str "TESTVERDICT-EXIT\t" (if (= outcome "fail") 1 0) "\t1\t1")]))
       "\n"))

(defn- ingest!
  "Run the script over `files`, a map of verdict file name to contents, as CI run `run-id`
  at `commit`, into `stores`.  The run's branch is given; none is read from the
  environment, so a CI job running this test records nothing of its own."
  [^File stores run-id commit files]
  (let [dir (temp-dir "vaelii-ci-history-")]
    (try (doseq [[name text] files] (spit (io/file dir name) text))
         (let [env (-> (into {} (System/getenv))
                       (dissoc "GITHUB_HEAD_REF" "GITHUB_REF_NAME" "GITHUB_REF_TYPE")
                       (assoc "GITHUB_RUN_ID" (str run-id) "GITHUB_RUN_ATTEMPT" "1"))
               r (shell/sh tu/bash (tu/posix-path "scripts/ci-history-ingest.sh")
                           @greenshift (tu/posix-path dir) (tu/posix-path stores)
                           "--commit" commit "--branch" "feature-x"
                           :env env)]
           (is (= 0 (:exit r)) (:err r))
           r)
         (finally (delete-tree dir)))))

(defn- select
  "`greenshift select` over the memory leg's store, with no minimum run count."
  [^File stores]
  (let [r (shell/sh @greenshift "select" "--db" (tu/posix-path (io/file stores "history-memory.sqlite"))
                    "--min-runs" "1")]
    (is (= 0 (:exit r)) (:err r))
    (:out r)))

(defn- selected-first
  "The tests `select` lists as rich, run first, as `ns/name`."
  [out]
  (set (for [line (str/split-lines out)
             :let [[kind _ _ ns name] (str/split line #"\t")]
             :when (= "rich" kind)]
         (str ns "/" name))))

(defn- store-bytes
  "Each file in `stores`, by name, as its bytes in a vector."
  [^File stores]
  (into (sorted-map)
        (for [^File f (.listFiles stores)]
          [(.getName f) (vec (Files/readAllBytes (.toPath f)))])))

(deftest a-red-pull-request-run-keeps-its-test-selected-after-the-fix
  (with-greenshift
    (let [stores (temp-dir "vaelii-ci-history-red-")
          green-only (temp-dir "vaelii-ci-history-green-")]
      (try
        (ingest! stores 101 "aaaaaaa" {"verdicts-memory-1.tsv" (shard "fail")})
        (ingest! stores 102 "bbbbbbb" {"verdicts-memory-1.tsv" (shard "pass")})
        (is (contains? (selected-first (select stores)) "t.a-test/broken")
            "the test that failed on the pull request runs first after the green run")
        (testing "the control: the green run alone selects nothing first"
          (ingest! green-only 102 "bbbbbbb" {"verdicts-memory-1.tsv" (shard "pass")})
          (is (= #{} (selected-first (select green-only)))))
        (finally (delete-tree stores) (delete-tree green-only))))))

(deftest a-run-with-no-suite-leg-records-nothing-between-two-full-runs
  (with-greenshift
    (let [stores (temp-dir "vaelii-ci-history-draft-")
          straight (temp-dir "vaelii-ci-history-straight-")]
      (try
        (ingest! stores 201 "aaaaaaa" {"verdicts-memory-1.tsv" (shard "pass")})
        (let [bytes (store-bytes stores)
              out (select stores)]
          (testing "a fast job's lines, under a leg name no history job reads"
            (let [{:keys [out err]} (ingest! stores 202 "ccccccc" {"verdicts-fast-1.tsv" (shard "fail")})]
              (is (not (str/includes? out "recorded")) out)
              (is (str/includes? err "memory: no verdict file") err)))
          (testing "a draft job's run, with no verdict file at all"
            (ingest! stores 203 "ccccccc" {}))
          (is (= bytes (store-bytes stores)) "the store is byte-identical")
          (is (= out (select stores)) "select answers the same"))
        (ingest! stores 204 "bbbbbbb" {"verdicts-memory-1.tsv" (shard "fail")})
        (ingest! straight 201 "aaaaaaa" {"verdicts-memory-1.tsv" (shard "pass")})
        (ingest! straight 204 "bbbbbbb" {"verdicts-memory-1.tsv" (shard "fail")})
        (is (= (select straight) (select stores))
            "the second full run selects as it would with nothing between")
        (finally (delete-tree stores) (delete-tree straight))))))

(deftest a-leg-that-stopped-early-is-recorded-partial
  (with-greenshift
    (let [stores (temp-dir "vaelii-ci-history-partial-")]
      (try
        (let [{:keys [err]} (ingest! stores 301 "aaaaaaa" {"verdicts-memory-1.tsv" (shard "fail" :no-end true)})]
          (is (str/includes? err "no TESTVERDICT-END line") err))
        (testing "a partial run is never a full one, so select has no history to answer from"
          (let [r (shell/sh @greenshift "select" "--db"
                            (tu/posix-path (io/file stores "history-memory.sqlite")) "--min-runs" "1")]
            (is (not= 0 (:exit r)) (:out r))))
        (finally (delete-tree stores))))))
