#!/usr/bin/env python3
"""scripts/ci-log-verdicts.py — a test.yml run's verdict files, inferred from its job log.

    scripts/ci-log-verdicts.py <run.log> <repo> <out-dir>

Runs older than the `TESTVERDICT` lines (vaelii.ns-counts) left a job log and no
`verdicts-*` artifact.  This script reads such a log, as `gh run view <id> --log` prints
it, and writes `<out-dir>/verdicts-<leg>-<shard>.tsv` for each shard job, in the format
scripts/ci-verdicts-junit.sh reads, so scripts/ci-history-ingest.sh's path can record the
run.  An inferred run goes into the history under a source of its own, `lein-log-<leg>`,
never `lein-<leg>`.  The rules are the ones a blind check against real verdict files
found safe, and they are frozen: the check measures this parser as it stands.

 1. A line is `job<TAB>step<TAB>text`; the timestamp and a byte-order mark are stripped.
    Only the jobs `memory-shard-N` and `disk-shard-N` are read.  Step names are not
    trusted (`gh` prints most as UNKNOWN STEP).
 2. Every line containing `TESTVERDICT` is dropped, and every line starting `##[error]`
    but the runner's `##[error]The operation was canceled`.
 3. The suite step runs from a `##[group]Run set -o pipefail` line with `ci-shard.sh`
    within the next 12 lines to the next `##[group]Run ` line.
 4. The main run ends at the first `Ran N tests containing M assertions.` line; what
    follows it is a rerun (scripts/lib/ns-timings.sh) and is counted, not read.
 5. `lein test <ns>` (an argument not starting `:`) starts a namespace.  `FAIL in (v)` and
    `ERROR in (v)` belong to the last started namespace; `(outer inner)` fails both vars,
    and `()` leaves the whole namespace out of inference.  `SKIP <ns/var>: ` skips a var.
 6. The source is the tree at the job's checkout (`HEAD is now at <sha>`, the merge
    commit for a pull request run; a push run's checkout prints no such line, and its
    commit is the one the checkout's `git log -1 --format=%H` prints).  Its vars are every `deftest`, `defspec` and
    `deftest-kb` in `test/**/*.clj(c)` at any depth, outside `(comment ...)` and `#_`.
    A var's marks are its own metadata over its namespace's.  project.clj's `:default`
    selector must exclude exactly `:slow :multi-jvm :fuzz :full-kb :red`, or the run
    is refused.
 7. A shard is partial (no inferred passes; failures and skips still recorded) when the
    main run has no `Ran` line, when the job has the runner's cancel line, or when the
    inferred pass+fail+skip count differs from `Ran N`, except that N one more than the
    count is allowed when the summary reads `0 failures, 0 errors`.
 8. Inferred passes: every default-selected var of every started namespace not left
    out, minus the failed and skipped vars.

A partial shard's file has no `TESTVERDICT-END` line, which is what makes
scripts/ci-verdicts-junit.sh call the leg partial.  A shard job with no suite step
writes no file, so the leg's missing shard makes it partial too.  The times are 0: a
log has none per test.  The `TESTVERDICT-EXIT` status is 1 when a failure or an error
was recorded and 0 otherwise.

stdout has one row per shard job: job, full|partial|none, the reasons, passes, failures
and errors, skips, `Ran` N, and the rerun lines ignored.  Exit status: 0 done, 2 usage,
3 the selector differs, 4 the checkout commit is missing from <repo> (fetch it and run
again; nothing is written).  Only git objects are read: nothing here runs a test.
"""

import collections
import os
import re
import subprocess
import sys

TS = re.compile(r"^\d{4}-\d\d-\d\dT[\d:.]+Z ?")
JOB = re.compile(r"^(memory|disk)-shard-(\d+)$")
START = re.compile(r"^lein test (\S+)$")
FAILRE = re.compile(r"^(FAIL|ERROR) in \((.*?)\) ")
SKIPL = re.compile(r"^SKIP (\S+?): ")
RAN = re.compile(r"^Ran (\d+) tests containing (\d+) assertions\.")
SUMMARY = re.compile(r"^(\d+) failures, (\d+) errors\.")
HEAD = re.compile(r"^HEAD is now at ([0-9a-f]{7,40})\b")
FETCHED = re.compile(r"\+([0-9a-f]{40}):")
SHARDARGS = re.compile(r'ci-shard\.sh "?(\d+)"? "?(\d+)"?')
CANCEL = "##[error]The operation was canceled"
MARKS = ("slow", "multi-jvm", "fuzz", "full-kb", "red")


class Refused(Exception):
    def __init__(self, status, msg):
        super().__init__(msg)
        self.status = status


# ---- the log -------------------------------------------------------------------------

def read_jobs(path):
    """job -> its kept lines, in order (rules 1 and 2)."""
    jobs = collections.OrderedDict()
    with open(path, encoding="utf-8", errors="replace") as f:
        for raw in f:
            parts = raw.rstrip("\r\n").split("\t", 2)
            if len(parts) < 3:
                continue
            job, _step, text = parts
            job = job.lstrip("﻿")
            if not JOB.match(job):
                continue
            text = TS.sub("", text.lstrip("﻿")).lstrip("﻿")
            if "TESTVERDICT" in text:
                continue
            if text.startswith("##[error]") and not text.startswith(CANCEL):
                continue
            jobs.setdefault(job, []).append(text)
    return jobs


def checkout_sha(lines):
    """The full sha of the job's `HEAD is now at`, from the fetch line that names it.  A
    push run's checkout (`checkout -B <branch>`) prints no such line, so its commit is the
    one the checkout's own `git log -1 --format=%H` prints."""
    short = None
    full = set()
    logged = None
    for i, t in enumerate(lines):
        m = FETCHED.search(t)
        if m:
            full.add(m.group(1))
        m = HEAD.match(t)
        if m:
            short = m.group(1)
            break
        if logged is None and t.endswith("git log -1 --format=%H") and i + 1 < len(lines) \
                and re.fullmatch(r"[0-9a-f]{40}", lines[i + 1]):
            logged = lines[i + 1]
        if t == "##[group]Run set -o pipefail":
            break
    if short is None:
        return (logged, logged) if logged else (None, None)
    hits = [s for s in full if s.startswith(short)]
    return short, (hits[0] if len(hits) == 1 else None)


def parse_job(lines):
    """What rules 3 to 5 read from one job's lines."""
    s = None
    for i, t in enumerate(lines):
        if t == "##[group]Run set -o pipefail" and any("ci-shard.sh" in x for x in lines[i:i + 12]):
            s = i
            break
    if s is None:
        return None
    e = next((k for k in range(s + 1, len(lines)) if lines[k].startswith("##[group]Run ")), len(lines))
    body = lines[s:e]
    shardargs = None
    for t in body[:12]:
        m = SHARDARGS.search(t)
        if m:
            shardargs = (int(m.group(1)), int(m.group(2)))
            break
    ranidx = next((k for k, t in enumerate(body) if RAN.match(t)), None)
    main = body if ranidx is None else body[:ranidx + 1]
    rerun = [] if ranidx is None else body[ranidx + 1:]
    summary = None
    if ranidx is not None:
        # the line after Ran; a step-closing line does not count as a summary
        for t in body[ranidx + 1:ranidx + 2]:
            m = SUMMARY.match(t)
            if m:
                summary = (int(m.group(1)), int(m.group(2)))
    started, fails, errors, skips, excluded = [], set(), set(), set(), set()
    cur = None
    for t in main:
        m = START.match(t)
        if m and not m.group(1).startswith(":"):
            cur = m.group(1)
            started.append(cur)
            continue
        m = SKIPL.match(t)
        if m:
            skips.add(m.group(1))
            continue
        m = FAILRE.match(t)
        if m and cur is not None:
            names = m.group(2).split()
            if not names:
                excluded.add(cur)
            for nm in names:
                (fails if m.group(1) == "FAIL" else errors).add(f"{cur}/{nm}")
    return {
        "started": started, "fails": fails, "errors": errors - fails, "skips": skips,
        "excluded": excluded, "ran": int(RAN.match(body[ranidx]).group(1)) if ranidx is not None else None,
        "summary": summary, "rerun_lines": len(rerun), "shardargs": shardargs,
        "cancelled": any(t.startswith(CANCEL) for t in lines),
    }


# ---- the source tree -----------------------------------------------------------------

def git(repo, *args, data=None):
    return subprocess.run(["git", "-C", repo, *args], input=data, capture_output=True, check=False)


def resolve(repo, short, full):
    for cand in [c for c in (full, short) if c]:
        p = git(repo, "rev-parse", "--verify", "--quiet", cand + "^{commit}")
        if p.returncode == 0:
            return p.stdout.decode().strip()
    raise Refused(4, f"commit {full or short} is not in {repo}; fetch it and run again")


def check_selector(repo, sha):
    p = git(repo, "show", f"{sha}:project.clj")
    if p.returncode != 0:
        raise Refused(3, f"no project.clj at {sha}")
    text = p.stdout.decode("utf-8", "replace")
    i = text.find(":test-selectors")
    j = text.find(":default", i) if i >= 0 else -1
    k = text.find("(", j) if j >= 0 else -1
    if k < 0:
        raise Refused(3, f"project.clj at {sha} has no :test-selectors :default fn")
    depth, end = 0, k
    for end in range(k, len(text)):
        if text[end] == "(":
            depth += 1
        elif text[end] == ")":
            depth -= 1
            if depth == 0:
                break
    form = text[k:end + 1]
    got = re.findall(r"\(:([\w.*+!?-]+) m\)", form)
    if "(not (or" not in form or sorted(got) != sorted(MARKS):
        raise Refused(3, f"project.clj at {sha}: the :default selector is {form!r}, "
                         f"not one that excludes exactly :{' :'.join(MARKS)}")


class Sym(str):
    pass


class Kw(str):
    pass


class L(list):
    pass


class V(list):
    pass


class M(list):
    pass


class Meta:
    def __init__(self, meta, form):
        self.meta, self.form = meta, form


DELIM = set("()[]{}\"; \t\n\r,")
SKIP = object()


def read_all(src):
    """The top-level forms of a Clojure file, read just far enough to find test vars."""
    pos = 0
    n = len(src)

    def ws():
        nonlocal pos
        while pos < n:
            c = src[pos]
            if c in " \t\n\r,":
                pos += 1
            elif c == ";":
                while pos < n and src[pos] != "\n":
                    pos += 1
            else:
                break

    def token():
        nonlocal pos
        s = pos
        while pos < n and src[pos] not in DELIM:
            pos += 1
        return src[s:pos]

    def seq(end, cls):
        nonlocal pos
        out = cls()
        while True:
            ws()
            if pos >= n:
                return out
            if src[pos] == end:
                pos += 1
                return out
            f = form()
            if f is not SKIP:
                out.append(f)

    def metamap(m):
        if isinstance(m, Kw):
            return {m: True}
        if isinstance(m, M):
            return {m[i]: m[i + 1] for i in range(0, len(m) - 1, 2) if isinstance(m[i], Kw)}
        return {}

    def form():
        nonlocal pos
        ws()
        if pos >= n:
            return SKIP
        c = src[pos]
        if c == "(":
            pos += 1
            return seq(")", L)
        if c == "[":
            pos += 1
            return seq("]", V)
        if c == "{":
            pos += 1
            return seq("}", M)
        if c in ")]}":
            pos += 1
            return SKIP
        if c == '"':
            pos += 1
            while pos < n and src[pos] != '"':
                pos += 2 if src[pos] == "\\" else 1
            pos += 1
            return "str"
        if c == "\\":
            pos += 2
            while pos < n and src[pos] not in DELIM:
                pos += 1
            return "char"
        if c in "'`~@":
            pos += 1
            if c == "~" and pos < n and src[pos] == "@":
                pos += 1
            return form()
        if c == "^":
            pos += 1
            m = form()
            return Meta(metamap(m), form())
        if c == "#":
            pos += 1
            d = src[pos] if pos < n else ""
            if d == "_":
                pos += 1
                form()
                return SKIP
            if d == "{":
                pos += 1
                return seq("}", V)
            if d == "(":
                pos += 1
                return seq(")", L)
            if d == '"':
                return form()
            if d == "'":
                pos += 1
                return form()
            if d == "?":
                pos += 1
                if pos < n and src[pos] == "@":
                    pos += 1
                return form()
            if d == "#":
                pos += 1
                token()
                return "sym"
            token()
            return form()  # a tagged literal
        t = token()
        if t.startswith(":"):
            return Kw(t.lstrip(":"))
        if t == "true":
            return True
        return Sym(t)

    forms = []
    while True:
        ws()
        if pos >= n:
            break
        f = form()
        if f is not SKIP:
            forms.append(f)
    return forms


def unmeta(f):
    md = {}
    while isinstance(f, Meta):
        md.update(f.meta)
        f = f.form
    return md, f


def file_vars(src):
    """(ns, {var: default-selected?}) for one file's text."""
    forms = read_all(src)
    ns, nsmeta = None, {}
    for f in forms:
        _, f2 = unmeta(f)
        if isinstance(f2, L) and f2 and f2[0] == "ns" and len(f2) > 1:
            nsmeta, nm = unmeta(f2[1])
            ns = str(nm)
            if len(f2) > 2 and isinstance(f2[2], M):
                m = f2[2]
                nsmeta.update({m[i]: m[i + 1] for i in range(0, len(m) - 1, 2) if isinstance(m[i], Kw)})
            break
    out = {}
    if not ns:
        return None, out

    def walk(f):
        _, f = unmeta(f)
        if not isinstance(f, (L, V, M)):
            return
        if isinstance(f, L) and f and isinstance(f[0], Sym):
            head = f[0].split("/")[-1]
            if head == "comment":
                return
            if head in ("deftest", "defspec", "deftest-kb") and len(f) > 1:
                md, nm = unmeta(f[1])
                if isinstance(nm, Sym):
                    marks = dict(nsmeta)
                    marks.update(md)
                    out[str(nm)] = not any(marks.get(k) not in (None, False, "false", "nil") for k in MARKS)
                return
        for g in f:
            walk(g)

    for f in forms:
        walk(f)
    return ns, out


def source_vars(repo, sha):
    """ns -> {var: default-selected?} for every test file at sha (rule 6)."""
    ls = git(repo, "ls-tree", "-r", "--name-only", sha, "--", "test")
    if ls.returncode != 0:
        raise Refused(4, f"cannot list test/ at {sha}: {ls.stderr.decode().strip()}")
    paths = [p for p in ls.stdout.decode().split("\n") if re.search(r"\.cljc?$", p)]
    raw = git(repo, "cat-file", "--batch", data="".join(f"{sha}:{p}\n" for p in paths).encode()).stdout
    src = collections.defaultdict(dict)
    i = 0
    for _p in paths:
        nl = raw.index(b"\n", i)
        hdr = raw[i:nl].split()
        size = int(hdr[2])
        text = raw[nl + 1:nl + 1 + size].decode("utf-8", "replace")
        i = nl + 1 + size + 1
        ns, vs = file_vars(text)
        if ns:
            src[ns].update(vs)
    return src


# ---- inference -----------------------------------------------------------------------

def infer(job, p, src):
    """(verdict rows, file text or None, report row) for one shard job (rules 7 and 8)."""
    leg, shard = JOB.match(job).groups()
    if p is None:
        return None, None, [job, "none", "no suite step", 0, 0, 0, "", 0]
    shard_no, of = p["shardargs"] if p["shardargs"] else (int(shard), None)
    bad = p["fails"] | p["errors"]
    why = []
    if p["ran"] is None:
        why.append("no Ran line")
    if p["cancelled"]:
        why.append("cancelled")
    passes = set()
    if not why:
        for ns in dict.fromkeys(p["started"]):
            if ns in p["excluded"]:
                continue
            for var, selected in src.get(ns, {}).items():
                k = f"{ns}/{var}"
                if selected and k not in bad and k not in p["skips"]:
                    passes.add(k)
        count = len(passes) + len(bad) + len(p["skips"] - bad)
        extra = p["ran"] - count
        if not (extra == 0 or (extra == 1 and p["summary"] == (0, 0))):
            why.append(f"inferred {count} against Ran {p['ran']}")
            passes = set()
    rows = [(k, "fail") for k in p["fails"]] + [(k, "error") for k in p["errors"]]
    rows += [(k, "skip") for k in p["skips"] - bad] + [(k, "pass") for k in passes]
    rows.sort()
    if of is None:
        of = 0
    text = "".join(f"TESTVERDICT\t{k}\t{o}\t0\n" for k, o in rows)
    if not why:
        text += "TESTVERDICT-END\n"
    text += f"TESTVERDICT-EXIT\t{1 if bad else 0}\t{shard_no}\t{of}\n"
    report = [job, "partial" if why else "full", "; ".join(why), len(passes), len(bad),
              len(p["skips"] - bad), "" if p["ran"] is None else p["ran"], p["rerun_lines"]]
    return (leg, shard_no), text, report


def main(argv):
    if len(argv) != 3:
        print("usage: scripts/ci-log-verdicts.py <run.log> <repo> <out-dir>", file=sys.stderr)
        return 2
    log, repo, out = argv
    if not os.path.isfile(log) or not os.path.isdir(out):
        print("usage: scripts/ci-log-verdicts.py <run.log> <repo> <out-dir>", file=sys.stderr)
        return 2
    jobs = read_jobs(log)

    def order(j):
        m = JOB.match(j)
        return (m.group(1), int(m.group(2)))

    trees = {}
    results = []
    try:
        for job in sorted(jobs, key=order):
            lines = jobs[job]
            p = parse_job(lines)
            src = {}
            if p is not None:
                short, full = checkout_sha(lines)
                if short is None:
                    raise Refused(4, f"{job}: no `HEAD is now at` line")
                sha = resolve(repo, short, full)
                if sha not in trees:
                    check_selector(repo, sha)
                    trees[sha] = source_vars(repo, sha)
                src = trees[sha]
                if p["shardargs"] is None:
                    # the leg's shard jobs, when the call is not spelled with numbers
                    leg = JOB.match(job).group(1)
                    p["shardargs"] = (int(JOB.match(job).group(2)),
                                      sum(1 for j in jobs if JOB.match(j).group(1) == leg))
            results.append(infer(job, p, src))
    except Refused as e:
        print(f"ci-log-verdicts: {e}", file=sys.stderr)
        return e.status
    for key, text, report in results:
        if key is not None:
            leg, shard = key
            with open(os.path.join(out, f"verdicts-{leg}-{shard}.tsv"), "w") as f:
                f.write(text)
        print("\t".join(str(x) for x in report))
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
