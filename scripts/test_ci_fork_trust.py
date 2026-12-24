#!/usr/bin/env python3
"""Tests of ci-fork-trust.sh against a fake GitHub API on 127.0.0.1 and the real
authorship checker. The checker is vaelii/.github's actions/authorship/check-authorship.py;
CI_FORK_TRUST_CHECKER names a copy of it, which the tests copy into a scratch directory.
Run: CI_FORK_TRUST_CHECKER=<path> python3 scripts/test_ci_fork_trust.py"""

import http.server
import json
import os
import shutil
import subprocess
import tempfile
import threading
import unittest

HERE = os.path.dirname(os.path.abspath(__file__))
SCRIPT = os.path.join(HERE, "ci-fork-trust.sh")

REPO = "upstream-example/proj"
FORK = "fork-owner-example/proj"
OWNER = "fork-owner-example"
BRANCH = "feature-x"
SHA = "a" * 40
NEWER = "b" * 40
PR = 7
BASE = "develop"

AUTHORS_FILE = "ada-example\nfork-owner-example  fork-owner@example.com\n"

LIST = f"/repos/{REPO}/pulls?state=open&head={OWNER}%3A{BRANCH}&per_page=100"
META = f"/repos/{REPO}/pulls/{PR}"
COMMITS = f"/repos/{REPO}/pulls/{PR}/commits?per_page=100"
MAIN = "main"


def authors_at(ref):
    return f"/repos/{REPO}/contents/.github/AUTHORS.roster?ref={ref}"


AUTHORS_AT_BASE = authors_at(BASE)


def checks_page(sha, page):
    return f"/repos/{REPO}/commits/{sha}/check-runs?check_name=DCO&filter=all&per_page=100&page={page}"


def pull(sha=SHA, head_repo=FORK, number=PR, draft=True, state="open", base=BASE):
    return {"number": number, "title": "a change", "state": state, "base": {"ref": base},
            "draft": draft,
            "head": {"sha": sha, "ref": BRANCH, "repo": {"full_name": head_repo}}}


def commit(login="fork-owner-example", email="fork-owner@example.com", sha=SHA):
    side = {"name": "Fork Owner", "email": email}
    return {"sha": sha, "author": {"login": login}, "committer": {"login": login},
            "commit": {"author": side, "committer": side,
                       "message": "a change\n\nSigned-off-by: Fork Owner <fork-owner@example.com>"}}


def check_run(conclusion="success", slug="dco", name="DCO", ident=10):
    return {"id": ident, "name": name, "status": "completed", "conclusion": conclusion,
            "app": {"slug": slug}}


def runs(*items, total=None):
    return {"total_count": len(items) if total is None else total, "check_runs": list(items)}


def ok(body):
    return (200, body)


def base_routes():
    """A fork pull request every condition vouches for."""
    return {
        LIST: [ok([pull()])],
        META: [ok(pull())],
        COMMITS: [ok([commit()])],
        AUTHORS_AT_BASE: [(200, AUTHORS_FILE)],
        checks_page(SHA, 1): [ok(runs(check_run()))],
    }


class FakeAPI:
    """Serves `routes`: a path with its query, to the responses it returns in turn. The
    last response repeats. A path with no route is a 404."""

    def __init__(self, routes):
        self.routes = {k: list(v) for k, v in routes.items()}
        self.seen = []
        api = self

        class Handler(http.server.BaseHTTPRequestHandler):
            def do_GET(self):
                api.seen.append(self.path)
                queue = api.routes.get(self.path)
                if not queue:
                    status, body = 404, {"message": "Not Found"}
                else:
                    status, body = queue[0] if len(queue) == 1 else queue.pop(0)
                data = (body if isinstance(body, str) else json.dumps(body)).encode()
                self.send_response(status)
                self.send_header("Content-Type", "application/json")
                self.send_header("Content-Length", str(len(data)))
                self.end_headers()
                self.wfile.write(data)

            def log_message(self, *_):
                pass

        self.server = http.server.ThreadingHTTPServer(("127.0.0.1", 0), Handler)
        self.url = f"http://127.0.0.1:{self.server.server_address[1]}"
        self.thread = threading.Thread(target=self.server.serve_forever, daemon=True)

    def __enter__(self):
        self.thread.start()
        return self

    def __exit__(self, *_):
        self.server.shutdown()
        self.server.server_close()


class ForkTrust(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        src = os.environ.get("CI_FORK_TRUST_CHECKER")
        if not src or not os.path.isfile(src):
            raise RuntimeError("set CI_FORK_TRUST_CHECKER to a copy of "
                               "vaelii/.github's actions/authorship/check-authorship.py")
        cls.tmp = tempfile.mkdtemp()
        cls.checker = os.path.join(cls.tmp, "check-authorship.py")
        shutil.copyfile(src, cls.checker)
        # A workflow_run event has no top-level pull_request. A checker called without
        # --pr reads this, finds none, and exits 0 having checked nothing.
        cls.event = os.path.join(cls.tmp, "event.json")
        with open(cls.event, "w") as f:
            json.dump({"workflow_run": {"head_sha": SHA, "pull_requests": []}}, f)

    @classmethod
    def tearDownClass(cls):
        shutil.rmtree(cls.tmp)

    def run_trust(self, routes, unset=(), **over):
        """(vouched value, stdout, exit status, paths requested)."""
        with FakeAPI(routes) as api:
            out = os.path.join(self.tmp, "github_output")
            open(out, "w").close()
            env = {
                "PATH": os.environ["PATH"],
                "GITHUB_API_URL": api.url,
                "GITHUB_TOKEN": "fake-token",
                "GITHUB_EVENT_PATH": self.event,
                "GITHUB_OUTPUT": out,
                "TRUST_REPO": REPO,
                "TRUST_HEAD_SHA": SHA,
                "TRUST_HEAD_REPO": FORK,
                "TRUST_HEAD_OWNER": OWNER,
                "TRUST_HEAD_BRANCH": BRANCH,
                "TRUST_CHECKER": self.checker,
                "TRUST_FORKS": f"other-example/proj {FORK}",
            }
            env.update(over)
            for name in unset:
                env.pop(name, None)
            p = subprocess.run(["bash", SCRIPT], env=env, capture_output=True, text=True,
                               timeout=60)
            with open(out) as f:
                written = f.read()
            seen = list(api.seen)
        lines = [ln for ln in written.splitlines() if ln.startswith("vouched=")]
        self.assertEqual(len(lines), 1, f"GITHUB_OUTPUT: {written!r}\n{p.stdout}\n{p.stderr}")
        self.assertIn(lines[0], p.stdout.splitlines())
        return lines[0][len("vouched="):], p.stdout, p.returncode, seen

    def assert_not_vouched(self, routes, notice, **over):
        vouched, stdout, rc, seen = self.run_trust(routes, **over)
        self.assertEqual(vouched, "", stdout)
        self.assertEqual(rc, 0, stdout)
        self.assertIn("::notice::", stdout)
        self.assertIn(notice, stdout)
        return seen

    def test_admitted_fork_with_dco_success_is_vouched(self):
        vouched, stdout, rc, seen = self.run_trust(base_routes())
        self.assertEqual((vouched, rc), (FORK, 0), stdout)
        self.assertIn(COMMITS, seen)
        self.assertIn(AUTHORS_AT_BASE, seen)

    def test_unadmitted_commit_is_not_vouched_through_the_real_checker(self):
        routes = base_routes()
        routes[COMMITS] = [ok([commit(login="mallory-example", email="m@example.com")])]
        seen = self.assert_not_vouched(routes, "rejected")
        # The checker read this pull request's commits: it was called with --pr and did
        # not take the exit-0 path that reads the event.
        self.assertIn(COMMITS, seen)

    def test_missing_authors_file_is_not_vouched_and_says_unchecked(self):
        routes = base_routes()
        del routes[AUTHORS_AT_BASE]
        seen = self.assert_not_vouched(routes, "could not be checked")
        self.assertIn(AUTHORS_AT_BASE, seen)

    def test_rejected_and_unchecked_notices_differ(self):
        rejected = base_routes()
        rejected[COMMITS] = [ok([commit(login="mallory-example", email="m@example.com")])]
        _, out1, _, _ = self.run_trust(rejected)
        unchecked = base_routes()
        del unchecked[AUTHORS_AT_BASE]
        _, out2, _, _ = self.run_trust(unchecked)
        self.assertIn("exited 1", out1)
        self.assertNotIn("could not be checked", out1)
        self.assertIn("exited 2", out2)
        self.assertNotIn("rejected", out2)

    def test_actions_posted_dco_and_authorship_runs_do_not_vouch(self):
        routes = base_routes()
        routes[checks_page(SHA, 1)] = [ok(runs(
            check_run(slug="github-actions", name="DCO", ident=20),
            check_run(slug="github-actions", name="authorship", ident=21)))]
        self.assert_not_vouched(routes, "DCO")

    def test_stale_run_is_not_vouched_before_the_checker_runs(self):
        routes = base_routes()
        routes[LIST] = [ok([pull(sha=NEWER)])]
        seen = self.assert_not_vouched(routes, "head")
        self.assertNotIn(META, seen)
        self.assertNotIn(COMMITS, seen)

    def test_head_moving_after_the_check_is_not_vouched(self):
        routes = base_routes()
        # The checker reads the pull request first; the script's re-read sees it moved.
        routes[META] = [ok(pull()), ok(pull(sha=NEWER))]
        seen = self.assert_not_vouched(routes, "moved")
        self.assertEqual(seen.count(META), 2)

    def test_dco_failure_is_not_vouched(self):
        routes = base_routes()
        routes[checks_page(SHA, 1)] = [ok(runs(check_run(conclusion="failure")))]
        self.assert_not_vouched(routes, "DCO")

    def test_newest_dco_run_decides(self):
        routes = base_routes()
        routes[checks_page(SHA, 1)] = [ok(runs(check_run(conclusion="success", ident=30),
                                               check_run(conclusion="failure", ident=31)))]
        self.assert_not_vouched(routes, "DCO")
        routes[checks_page(SHA, 1)] = [ok(runs(check_run(conclusion="failure", ident=30),
                                               check_run(conclusion="success", ident=31)))]
        vouched, stdout, _, _ = self.run_trust(routes)
        self.assertEqual(vouched, FORK, stdout)

    def test_missing_dco_run_is_not_vouched(self):
        routes = base_routes()
        routes[checks_page(SHA, 1)] = [ok(runs())]
        self.assert_not_vouched(routes, "DCO")

    def test_dco_run_on_a_later_page_is_read(self):
        routes = base_routes()
        others = [check_run(slug="github-actions", ident=i) for i in range(100)]
        routes[checks_page(SHA, 1)] = [ok(runs(*others, total=101))]
        routes[checks_page(SHA, 2)] = [ok(runs(check_run(ident=500), total=101))]
        vouched, stdout, _, _ = self.run_trust(routes)
        self.assertEqual(vouched, FORK, stdout)

    def test_short_check_run_listing_is_not_vouched(self):
        routes = base_routes()
        routes[checks_page(SHA, 1)] = [ok(runs(check_run(), total=101))]
        routes[checks_page(SHA, 2)] = [ok(runs(total=101))]
        self.assert_not_vouched(routes, "check runs")

    def test_zero_matching_pull_requests_is_not_vouched(self):
        routes = base_routes()
        routes[LIST] = [ok([])]
        self.assert_not_vouched(routes, "open pull request")

    def test_two_matching_pull_requests_is_not_vouched(self):
        routes = base_routes()
        routes[LIST] = [ok([pull(), pull(number=PR + 1)])]
        self.assert_not_vouched(routes, "open pull request")

    def test_head_repo_mismatch_is_not_vouched(self):
        routes = base_routes()
        routes[LIST] = [ok([pull(head_repo="someone-else-example/proj")])]
        self.assert_not_vouched(routes, "head repository")

    def test_api_500_on_any_read_is_not_vouched_and_exits_0(self):
        for path in (LIST, META, COMMITS, AUTHORS_AT_BASE, checks_page(SHA, 1)):
            with self.subTest(path=path):
                routes = base_routes()
                routes[path] = [(500, {"message": "boom"})]
                self.assert_not_vouched(routes, "")

    def test_ready_pull_request_is_not_vouched(self):
        routes = base_routes()
        routes[LIST] = [ok([pull(draft=False)])]
        seen = self.assert_not_vouched(routes, "draft")
        self.assertNotIn(COMMITS, seen)

    def test_pull_request_leaving_draft_during_the_check_is_not_vouched(self):
        routes = base_routes()
        # The checker reads the pull request first; the script's re-read sees it ready.
        routes[META] = [ok(pull()), ok(pull(draft=False))]
        seen = self.assert_not_vouched(routes, "draft")
        self.assertEqual(seen.count(META), 2)

    def test_pull_request_closed_during_the_check_is_not_vouched(self):
        routes = base_routes()
        routes[META] = [ok(pull()), ok(pull(state="closed"))]
        seen = self.assert_not_vouched(routes, "closed")
        self.assertEqual(seen.count(META), 2)

    def test_pull_request_base_changing_during_the_check_is_not_vouched(self):
        routes = base_routes()
        routes[META] = [ok(pull()), ok(pull(base=MAIN))]
        seen = self.assert_not_vouched(routes, "base branch")
        self.assertEqual(seen.count(META), 2)
        self.assertIn(AUTHORS_AT_BASE, seen)

    def test_checker_reads_the_authors_file_at_the_recorded_base_ref(self):
        routes = base_routes()
        routes[LIST] = [ok([pull(base=MAIN)])]
        routes[META] = [ok(pull(base=MAIN))]
        routes[authors_at(MAIN)] = [(200, AUTHORS_FILE)]
        vouched, stdout, rc, seen = self.run_trust(routes)
        self.assertEqual((vouched, rc), (FORK, 0), stdout)
        self.assertIn(authors_at(MAIN), seen)
        self.assertNotIn(AUTHORS_AT_BASE, seen)

    def test_base_switched_during_the_check_keeps_the_recorded_base(self):
        routes = base_routes()
        # The checker reads the pull request while its base is main; the re-read
        # sees the recorded base again. --base keeps the authors file at develop.
        routes[META] = [ok(pull(base=MAIN)), ok(pull())]
        routes[authors_at(MAIN)] = [(200, AUTHORS_FILE)]
        vouched, stdout, rc, seen = self.run_trust(routes)
        self.assertEqual((vouched, rc), (FORK, 0), stdout)
        self.assertIn(AUTHORS_AT_BASE, seen)
        self.assertNotIn(authors_at(MAIN), seen)

    def test_commits_ending_at_another_head_are_not_vouched(self):
        routes = base_routes()
        routes[COMMITS] = [ok([commit(sha=NEWER)])]
        self.assert_not_vouched(routes, "could not be checked")

    def test_commit_list_over_one_page_is_not_vouched(self):
        routes = base_routes()
        routes[COMMITS] = [ok([commit() for _ in range(101)])]
        self.assert_not_vouched(routes, "could not be checked")

    def test_pull_request_without_a_base_ref_is_not_vouched(self):
        routes = base_routes()
        routes[LIST] = [ok([pull(base="")])]
        seen = self.assert_not_vouched(routes, "base ref")
        self.assertNotIn(COMMITS, seen)

    def test_check_run_with_no_app_is_ignored(self):
        routes = base_routes()
        run = check_run()
        run["app"] = None
        routes[checks_page(SHA, 1)] = [ok(runs(run))]
        self.assert_not_vouched(routes, "DCO")

    def test_fork_not_on_the_allowlist_is_not_vouched_and_reads_nothing(self):
        seen = self.assert_not_vouched(base_routes(), "TRUST_FORKS",
                                       TRUST_FORKS="other-example/proj ada-example/proj")
        self.assertEqual(seen, [])

    def test_allowlist_is_case_insensitive(self):
        vouched, stdout, _, _ = self.run_trust(base_routes(),
                                               TRUST_FORKS="Fork-Owner-Example/PROJ")
        self.assertEqual(vouched, FORK, stdout)

    def test_empty_or_unset_allowlist_vouches_for_nothing(self):
        for over in ({"TRUST_FORKS": ""}, {"TRUST_FORKS": "   "}):
            with self.subTest(over=over):
                seen = self.assert_not_vouched(base_routes(), "TRUST_FORKS", **over)
                self.assertEqual(seen, [])
        seen = self.assert_not_vouched(base_routes(), "TRUST_FORKS", unset=("TRUST_FORKS",))
        self.assertEqual(seen, [])

    def test_malformed_input_is_not_vouched(self):
        self.assert_not_vouched(base_routes(), "TRUST_HEAD_SHA", TRUST_HEAD_SHA="not-a-sha")
        self.assert_not_vouched(base_routes(), "TRUST_REPO", TRUST_REPO="not-a-repo")
        self.assert_not_vouched(base_routes(), "TRUST_HEAD_REPO", TRUST_HEAD_REPO="not-a-repo")
        self.assert_not_vouched(base_routes(), "TRUST_HEAD_OWNER",
                                unset=("TRUST_HEAD_OWNER",))
        self.assert_not_vouched(base_routes(), "TRUST_HEAD_BRANCH",
                                unset=("TRUST_HEAD_BRANCH",))
        self.assert_not_vouched(base_routes(), "TRUST_CHECKER",
                                TRUST_CHECKER=os.path.join(self.tmp, "missing.py"))


if __name__ == "__main__":
    unittest.main(verbosity=1)
