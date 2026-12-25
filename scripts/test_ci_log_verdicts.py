#!/usr/bin/env python3
"""Tests of ci-log-verdicts.py over a scratch repository holding a few invented test
namespaces and small invented job logs, one test per rule in the script's header. The
verdict files it writes are read back by the real ci-verdicts-junit.sh.
Run: python3 scripts/test_ci_log_verdicts.py"""

import os
import shutil
import subprocess
import tempfile
import unittest

HERE = os.path.dirname(os.path.abspath(__file__))
SCRIPT = os.path.join(HERE, "ci-log-verdicts.py")
JUNIT = os.path.join(HERE, "ci-verdicts-junit.sh")

SELECTOR = "(fn [m & _] (not (or (:slow m) (:multi-jvm m) (:fuzz m) (:full-kb m) (:red m))))"
PROJECT = """(defproject sample "0.1.0"
  :test-selectors {:default   %s
                   :all       (fn [m & _] true)})
"""

# Four invented namespaces.
# In alpha: three run vars, a slow one, a commented one, a discarded one and a red var.
# In beta, a slow namespace: one var that turns :slow off, and a nested deftest-kb
# that inherits :slow.
# In gamma: two vars, for `FAIL in ()` and `(outer inner)`.
# In delta: a nested deftest-kb, a fuzz defspec and a run one.
FILES = {
    "test/sample/alpha_test.clj": """(ns sample.alpha-test
  (:require [clojure.test :refer [deftest is]]))

(deftest adds (is (= 2 (+ 1 1))))
(deftest subtracts (is (= 0 (- 1 1))))
(deftest ^:slow crawls (is true))
(deftest ^:red known-bad (is false))
(clojure.test/deftest multiplies (is (= 4 (* 2 2))))
(comment (deftest scratch (is true)))
#_(deftest discarded (is true))
""",
    "test/sample/beta_test.clj": """(ns ^:slow sample.beta-test
  (:require [clojure.test :refer [deftest is]] [sample.util :as tu]))

(deftest slow-by-namespace (is true))
(deftest ^{:slow false} fast-after-all (is true))
(let [x 1]
  (tu/deftest-kb nested-slow-kb (is (= 1 x))))
""",
    "test/sample/delta_test.clj": """(ns sample.delta-test
  (:require [clojure.test :refer [deftest is]] [sample.util :as tu]))

(let [x 1]
  (tu/deftest-kb nested-kb (is (= 1 x))))
(defspec ^:fuzz fuzzed 10 (prop/for-all [x gen/int] (= x x)))
(defspec checked 10 (prop/for-all [x gen/int] (= x x)))
""",
    "test/sample/gamma_test.clj": """(ns sample.gamma-test
  (:require [clojure.test :refer [deftest is]]))

(deftest outer (inner))
(deftest inner (is true))
""",
    "test/sample/util.clj": "(ns sample.util)\n",
}

TS = "2026-01-02T03:04:05.6789012Z "


class Repo:
    def __init__(self, root, selector=SELECTOR):
        self.root = root
        os.makedirs(root)
        self.git("init", "-q")
        for path, text in FILES.items():
            full = os.path.join(root, path)
            os.makedirs(os.path.dirname(full), exist_ok=True)
            with open(full, "w") as f:
                f.write(text)
        with open(os.path.join(root, "project.clj"), "w") as f:
            f.write(PROJECT % selector)
        self.git("add", "-A")
        self.git("-c", "user.name=Example", "-c", "user.email=example@example.com",
                 "commit", "-q", "-m", "fixture")
        self.sha = self.git("rev-parse", "HEAD").strip()

    def git(self, *args):
        return subprocess.run(["git", "-C", self.root, *args], check=True, capture_output=True,
                              text=True, env={**os.environ, "GIT_CONFIG_GLOBAL": os.devnull,
                                              "GIT_CONFIG_NOSYSTEM": "1"}).stdout


def checkout(sha, push=False):
    if push:
        return ["##[group]Run actions/checkout@0000", "[command]/usr/bin/git log -1 --format=%H", sha]
    return ["##[group]Run actions/checkout@0000",
            f"[command]/usr/bin/git -c protocol.version=2 fetch origin +{sha}:refs/remotes/pull/1/merge",
            f"HEAD is now at {sha[:7]} Merge 1111111 into 2222222"]


def suite(shard=1, of=1, leg="memory"):
    return ["##[group]Run set -o pipefail", "\x1b[36;1mset -o pipefail\x1b[0m",
            f'\x1b[36;1mnss=$(scripts/ci-shard.sh "{shard}" "{of}" --leg {leg} "${{w[@]}}")\x1b[0m',
            "##[endgroup]"]


def job(name, lines, bom=True):
    """A job's lines as `gh run view --log` prints them."""
    out = []
    for i, t in enumerate(lines):
        mark = "﻿" if bom and i % 2 else ""
        out.append(f"{name}\tUNKNOWN STEP\t{mark}{TS}{t}\n")
    return "".join(out)


def ran(n, fails=0, errors=0):
    return [f"Ran {n} tests containing {n * 2} assertions.", f"{fails} failures, {errors} errors."]


ALPHA_RUN = ["sample.alpha-test/adds", "sample.alpha-test/multiplies", "sample.alpha-test/subtracts"]


class LogVerdicts(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.tmp = tempfile.mkdtemp()
        cls.repo = Repo(os.path.join(cls.tmp, "repo"))
        cls.n = 0

    @classmethod
    def tearDownClass(cls):
        shutil.rmtree(cls.tmp)

    def convert(self, log_text, repo=None):
        """(exit status, stdout rows, stderr, {file: verdict rows}, out dir)."""
        type(self).n += 1
        d = os.path.join(self.tmp, f"case-{self.n}")
        out = os.path.join(d, "out")
        os.makedirs(out)
        log = os.path.join(d, "run.log")
        with open(log, "w", encoding="utf-8") as f:
            f.write(log_text)
        p = subprocess.run(["python3", SCRIPT, log, (repo or self.repo).root, out],
                           capture_output=True, text=True, timeout=60)
        files = {}
        for name in sorted(os.listdir(out)):
            with open(os.path.join(out, name)) as f:
                files[name] = [ln.rstrip("\n").split("\t") for ln in f]
        rows = [ln.split("\t") for ln in p.stdout.splitlines()]
        return p.returncode, rows, p.stderr, files, out

    def verdicts(self, rows):
        return {r[1]: r[2] for r in rows if r[0] == "TESTVERDICT"}

    def junit(self, out, leg="memory"):
        p = subprocess.run(["bash", JUNIT, leg, out, os.path.join(out, f"junit-{leg}.xml")],
                           capture_output=True, text=True, timeout=60)
        self.assertEqual(p.returncode, 0, p.stderr)
        return p.stdout.strip()

    def one_shard(self, body, sha=None, push=False, extra=""):
        return job("memory-shard-1", checkout(sha or self.repo.sha, push) + suite() + body) + extra

    # ---- rule 1 -------------------------------------------------------------------
    def test_timestamps_and_marks_are_stripped_and_other_jobs_ignored(self):
        other = job("asp", ["lein test sample.gamma-test", "FAIL in (inner) (gamma_test.clj:5)"])
        rc, rows, err, files, out = self.convert(
            other + self.one_shard(["lein test sample.alpha-test"] + ran(3)))
        self.assertEqual(rc, 0, err)
        v = self.verdicts(files["verdicts-memory-1.tsv"])
        self.assertEqual(sorted(v), ALPHA_RUN)
        self.assertEqual(set(v.values()), {"pass"})
        self.assertEqual([r[0] for r in rows], ["memory-shard-1"])
        self.assertEqual(self.junit(out), "full")

    # ---- rule 2 -------------------------------------------------------------------
    def test_verdict_and_error_lines_are_never_read(self):
        body = ["lein test sample.alpha-test",
                "TESTVERDICT\tsample.alpha-test/adds\tfail\t3",
                "##[error]FAIL in (subtracts) (alpha_test.clj:5)"] + ran(3)
        rc, rows, err, files, _ = self.convert(self.one_shard(body))
        self.assertEqual(rc, 0, err)
        v = self.verdicts(files["verdicts-memory-1.tsv"])
        self.assertEqual(v, {k: "pass" for k in ALPHA_RUN})

    # ---- rule 3 -------------------------------------------------------------------
    def test_only_the_shard_step_is_read(self):
        # A pipefail step with no ci-shard.sh call before it, and a step after it, each
        # print lines that would otherwise fail a test.
        # The reader looks at the group line and the 11 lines after it, so the
        # ci-shard.sh call 12 lines on belongs to the next step.
        before = (["##[group]Run set -o pipefail", "set -o pipefail"] + ["  ENV: x"] * 10
                  + ["##[endgroup]", "lein test sample.gamma-test", "FAIL in (inner) (gamma_test.clj:5)"])
        after = ["##[group]Run actions/upload-artifact@0000", "lein test sample.gamma-test",
                 "FAIL in (outer) (gamma_test.clj:4)"]
        text = job("memory-shard-1", checkout(self.repo.sha) + before + suite()
                   + ["lein test sample.alpha-test"] + ran(3) + after)
        rc, rows, err, files, _ = self.convert(text)
        self.assertEqual(rc, 0, err)
        self.assertEqual(self.verdicts(files["verdicts-memory-1.tsv"]), {k: "pass" for k in ALPHA_RUN})

    def test_a_job_without_the_shard_step_writes_no_file_and_its_leg_is_partial(self):
        text = (job("memory-shard-1", checkout(self.repo.sha) + suite(1, 2)
                    + ["lein test sample.alpha-test"] + ran(3))
                + job("memory-shard-2", checkout(self.repo.sha) + ["##[group]Run actions/cache@0000"]))
        rc, rows, err, files, out = self.convert(text)
        self.assertEqual(rc, 0, err)
        self.assertEqual(list(files), ["verdicts-memory-1.tsv"])
        self.assertEqual(rows[1][:3], ["memory-shard-2", "none", "no suite step"])
        self.assertEqual(self.junit(out), "partial")

    # ---- rule 4 -------------------------------------------------------------------
    def test_a_rerun_after_the_main_ran_line_is_counted_and_ignored(self):
        body = (["lein test sample.alpha-test"] + ran(3)
                + ["lein test sample.gamma-test", "FAIL in (outer) (gamma_test.clj:4)"] + ran(2, 1))
        rc, rows, err, files, _ = self.convert(self.one_shard(body))
        self.assertEqual(rc, 0, err)
        self.assertEqual(self.verdicts(files["verdicts-memory-1.tsv"]), {k: "pass" for k in ALPHA_RUN})
        self.assertEqual(rows[0][1], "full")
        self.assertEqual(rows[0][7], "5")  # the summary line and the four rerun lines

    # ---- rule 5 -------------------------------------------------------------------
    def test_fail_in_empty_parens_leaves_the_namespace_out(self):
        body = ["lein test sample.alpha-test", "lein test sample.gamma-test",
                "FAIL in () (gamma_test.clj:1)"] + ran(3, 1)
        rc, rows, err, files, _ = self.convert(self.one_shard(body))
        self.assertEqual(rc, 0, err)
        v = self.verdicts(files["verdicts-memory-1.tsv"])
        self.assertEqual(v, {k: "pass" for k in ALPHA_RUN})
        self.assertFalse(any(k.startswith("sample.gamma-test/") for k in v))

    def test_fail_in_outer_inner_fails_both_vars(self):
        body = ["lein test sample.alpha-test", "lein test sample.gamma-test",
                "FAIL in (outer inner) (gamma_test.clj:5)"] + ran(5, 1)
        rc, rows, err, files, out = self.convert(self.one_shard(body))
        self.assertEqual(rc, 0, err)
        v = self.verdicts(files["verdicts-memory-1.tsv"])
        self.assertEqual(v["sample.gamma-test/outer"], "fail")
        self.assertEqual(v["sample.gamma-test/inner"], "fail")
        self.assertEqual(self.junit(out), "full")
        self.assertEqual(files["verdicts-memory-1.tsv"][-1], ["TESTVERDICT-EXIT", "1", "1", "1"])

    def test_error_lines_are_errors_and_the_last_started_namespace_owns_them(self):
        body = ["lein test sample.gamma-test", "lein test sample.alpha-test",
                "ERROR in (adds) (alpha_test.clj:4)"] + ran(5, 0, 1)
        rc, rows, err, files, _ = self.convert(self.one_shard(body))
        self.assertEqual(rc, 0, err)
        v = self.verdicts(files["verdicts-memory-1.tsv"])
        self.assertEqual(v["sample.alpha-test/adds"], "error")
        self.assertEqual(v["sample.gamma-test/outer"], "pass")

    def test_skip_lines_mark_the_var_skipped(self):
        body = ["lein test sample.alpha-test", "SKIP sample.alpha-test/adds: no solver here"] + ran(3)
        rc, rows, err, files, out = self.convert(self.one_shard(body))
        self.assertEqual(rc, 0, err)
        v = self.verdicts(files["verdicts-memory-1.tsv"])
        self.assertEqual(v["sample.alpha-test/adds"], "skip")
        self.assertEqual(v["sample.alpha-test/subtracts"], "pass")
        self.assertEqual(rows[0][1], "full")

    def test_a_selector_argument_is_not_a_namespace(self):
        body = ["lein test :only sample.gamma-test/inner", "lein test sample.alpha-test"] + ran(3)
        rc, rows, err, files, _ = self.convert(self.one_shard(body))
        self.assertEqual(rc, 0, err)
        self.assertEqual(sorted(self.verdicts(files["verdicts-memory-1.tsv"])), ALPHA_RUN)

    # ---- rule 6 -------------------------------------------------------------------
    def test_source_vars_follow_marks_comments_and_discards(self):
        body = ["lein test sample.alpha-test", "lein test sample.beta-test",
                "lein test sample.delta-test"] + ran(6)
        rc, rows, err, files, _ = self.convert(self.one_shard(body))
        self.assertEqual(rc, 0, err)
        v = self.verdicts(files["verdicts-memory-1.tsv"])
        self.assertEqual(sorted(v), ALPHA_RUN + ["sample.beta-test/fast-after-all",
                                                 "sample.delta-test/checked",
                                                 "sample.delta-test/nested-kb"])

    def test_a_push_run_reads_the_commit_the_checkout_logged(self):
        rc, rows, err, files, _ = self.convert(
            self.one_shard(["lein test sample.alpha-test"] + ran(3), push=True))
        self.assertEqual(rc, 0, err)
        self.assertEqual(sorted(self.verdicts(files["verdicts-memory-1.tsv"])), ALPHA_RUN)

    def test_a_missing_commit_is_refused_and_writes_nothing(self):
        rc, rows, err, files, _ = self.convert(
            self.one_shard(["lein test sample.alpha-test"] + ran(3), sha="c" * 40))
        self.assertEqual(rc, 4, err)
        self.assertIn("fetch it", err)
        self.assertEqual(files, {})

    def test_a_different_default_selector_is_refused(self):
        other = Repo(os.path.join(self.tmp, "other-selector"),
                     selector="(fn [m & _] (not (or (:slow m) (:fuzz m))))")
        rc, rows, err, files, _ = self.convert(
            self.one_shard(["lein test sample.alpha-test"] + ran(3), sha=other.sha), repo=other)
        self.assertEqual(rc, 3, err)
        self.assertIn(":default selector", err)
        self.assertEqual(files, {})

    # ---- rule 7 -------------------------------------------------------------------
    def test_no_ran_line_is_partial_with_failures_kept(self):
        body = ["lein test sample.alpha-test", "FAIL in (adds) (alpha_test.clj:4)",
                "lein test sample.gamma-test"]
        rc, rows, err, files, out = self.convert(self.one_shard(body))
        self.assertEqual(rc, 0, err)
        f = files["verdicts-memory-1.tsv"]
        self.assertEqual(self.verdicts(f), {"sample.alpha-test/adds": "fail"})
        self.assertNotIn(["TESTVERDICT-END"], f)
        self.assertEqual(rows[0][1:3], ["partial", "no Ran line"])
        self.assertEqual(self.junit(out), "partial")

    def test_cancelled_after_ran_is_partial(self):
        body = ["lein test sample.alpha-test"] + ran(3) + ["##[error]The operation was canceled."]
        rc, rows, err, files, out = self.convert(self.one_shard(body))
        self.assertEqual(rc, 0, err)
        self.assertEqual(self.verdicts(files["verdicts-memory-1.tsv"]), {})
        self.assertEqual(rows[0][1:3], ["partial", "cancelled"])
        self.assertEqual(self.junit(out), "partial")

    def test_cancel_in_a_later_step_still_makes_the_shard_partial(self):
        text = self.one_shard(["lein test sample.alpha-test"] + ran(3)
                              + ["##[group]Run actions/upload-artifact@0000",
                                 "##[error]The operation was canceled."])
        rc, rows, err, files, _ = self.convert(text)
        self.assertEqual(rows[0][1:3], ["partial", "cancelled"])

    def test_a_count_off_by_more_than_one_is_partial(self):
        rc, rows, err, files, out = self.convert(self.one_shard(["lein test sample.alpha-test"] + ran(5)))
        self.assertEqual(rc, 0, err)
        self.assertEqual(self.verdicts(files["verdicts-memory-1.tsv"]), {})
        self.assertEqual(rows[0][1:3], ["partial", "inferred 3 against Ran 5"])
        self.assertEqual(self.junit(out), "partial")

    def test_an_inferred_count_above_ran_is_partial(self):
        rc, rows, err, files, _ = self.convert(self.one_shard(["lein test sample.alpha-test"] + ran(2)))
        self.assertEqual(rows[0][1:3], ["partial", "inferred 3 against Ran 2"])

    def test_ran_one_above_the_count_is_full_with_no_failures(self):
        rc, rows, err, files, out = self.convert(self.one_shard(["lein test sample.alpha-test"] + ran(4)))
        self.assertEqual(rc, 0, err)
        self.assertEqual(rows[0][1], "full")
        self.assertEqual(self.verdicts(files["verdicts-memory-1.tsv"]), {k: "pass" for k in ALPHA_RUN})
        self.assertEqual(self.junit(out), "full")

    def test_ran_one_above_the_count_is_partial_with_a_failure(self):
        body = ["lein test sample.alpha-test", "FAIL in (adds) (alpha_test.clj:4)"] + ran(4, 1)
        rc, rows, err, files, out = self.convert(self.one_shard(body))
        self.assertEqual(rc, 0, err)
        self.assertEqual(rows[0][1:3], ["partial", "inferred 3 against Ran 4"])
        self.assertEqual(self.verdicts(files["verdicts-memory-1.tsv"]), {"sample.alpha-test/adds": "fail"})
        self.assertEqual(self.junit(out), "partial")

    def test_an_exact_count_with_a_failure_is_full(self):
        body = ["lein test sample.alpha-test", "FAIL in (adds) (alpha_test.clj:4)"] + ran(3, 1)
        rc, rows, err, files, out = self.convert(self.one_shard(body))
        self.assertEqual(rc, 0, err)
        self.assertEqual(rows[0][1], "full")
        v = self.verdicts(files["verdicts-memory-1.tsv"])
        self.assertEqual(v, {"sample.alpha-test/adds": "fail", "sample.alpha-test/multiplies": "pass",
                             "sample.alpha-test/subtracts": "pass"})
        self.assertEqual(self.junit(out), "full")

    # ---- rule 8 -------------------------------------------------------------------
    def test_passes_are_every_selected_var_of_every_started_namespace(self):
        body = ["lein test sample.alpha-test", "lein test sample.gamma-test",
                "FAIL in (inner) (gamma_test.clj:5)", "SKIP sample.alpha-test/subtracts: off"] + ran(5, 1)
        rc, rows, err, files, _ = self.convert(self.one_shard(body))
        self.assertEqual(rc, 0, err)
        self.assertEqual(self.verdicts(files["verdicts-memory-1.tsv"]), {
            "sample.alpha-test/adds": "pass", "sample.alpha-test/multiplies": "pass",
            "sample.alpha-test/subtracts": "skip", "sample.gamma-test/inner": "fail",
            "sample.gamma-test/outer": "pass"})
        self.assertEqual(rows[0][3:7], ["3", "1", "1", "5"])

    def test_the_shard_and_count_come_from_the_ci_shard_call(self):
        text = job("disk-shard-3", checkout(self.repo.sha) + suite(3, 4, "disk")
                   + ["lein test sample.alpha-test"] + ran(3))
        rc, rows, err, files, _ = self.convert(text)
        self.assertEqual(rc, 0, err)
        self.assertEqual(files["verdicts-disk-3.tsv"][-1], ["TESTVERDICT-EXIT", "0", "3", "4"])

    def test_usage_errors_exit_2(self):
        p = subprocess.run(["python3", SCRIPT, "only-one"], capture_output=True, text=True)
        self.assertEqual(p.returncode, 2)
        self.assertIn("usage", p.stderr)


if __name__ == "__main__":
    unittest.main()
