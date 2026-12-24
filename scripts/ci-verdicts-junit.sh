#!/usr/bin/env bash
# scripts/ci-verdicts-junit.sh — one CI leg's shard verdicts as a JUnit report.
#
#   scripts/ci-verdicts-junit.sh <leg> <dir> <out.xml>
#
# .github/workflows/test.yml's suite steps set VAELII_TEST_VERDICTS, so `lein test`
# prints a `TESTVERDICT` line per test var and a `TESTVERDICT-END` line after the last
# namespace (vaelii.ns-counts/install-verdicts!).  Each shard keeps those lines in
# `<dir>/verdicts-<leg>-<shard>.tsv` and appends one more, written by the step and not
# by the JVM:
#
#   TESTVERDICT-EXIT <lein's exit status> <shard> <shard count>
#
# This script writes the leg's lines to <out.xml>: one `<testsuite>` per namespace, and
# one `<testcase>` per test with its time in seconds.  A `<failure/>`, `<error/>` or
# `<skipped/>` child gives the outcome.  A test with several verdict lines is one case.
# That happens when every shard runs the test, or when another test calls it.
# greenshift ingest sums the times of a repeated case.  So the case takes the median
# time, the lower middle one for an even count.  It takes the most severe outcome in
# ingest's order: fail, error, pass, skip.  The script prints `full` or `partial` on
# stdout, which says whether `greenshift ingest` gets `--partial`.  The leg is partial when
#
#   - a shard of the count has no file: its job timed out or failed before the suite;
#   - a file has no TESTVERDICT-EXIT line: the step stopped before writing it;
#   - a file has no TESTVERDICT-END line: the JVM stopped before the last namespace
#     ended, so the tests after the one it was running have no verdict;
#   - a shard's `lein test` exited nonzero with no fail or error verdict: lein exits
#     1 only for a failure or an error, so another nonzero status is a run that broke.
#
# Each reason goes to stderr.  A run that failed a test, ended and said so is full: its
# failures are history like its passes.  The shard count is read from the files, so a
# leg with no file at all has none to compare against; it writes no report and exits 3.
# Usage errors exit 2.  Only the files' bytes are read: nothing here runs a test.
{ # one brace group, read whole before it runs: scripts/lint-shellcheck.sh says why
set -euo pipefail

usage() { echo "usage: scripts/ci-verdicts-junit.sh <leg> <dir> <out.xml>" >&2; exit 2; }
[[ $# -eq 3 ]] || usage
leg=$1 dir=$2 out=$3
[[ "$leg" =~ ^[a-z][a-z0-9-]*$ ]] || usage
[[ -d "$dir" ]] || { echo "ci-verdicts-junit: $dir is not a directory" >&2; exit 2; }

shopt -s nullglob
files=("$dir/verdicts-$leg-"*.tsv)
if (( ${#files[@]} == 0 )); then
  echo "ci-verdicts-junit: $leg: no verdict file in $dir" >&2
  exit 3
fi

# One awk pass over every file.  The report is built in memory, a suite per namespace
# in the order namespaces first appear, and written once the verdict is known.
LC_ALL=C awk -F '\t' -v leg="$leg" -v out="$out" -v apos="'" '
  function esc(s) {
    gsub(/&/, "\\&amp;", s); gsub(/</, "\\&lt;", s); gsub(/>/, "\\&gt;", s)
    gsub(/"/, "\\&quot;", s); gsub(apos, "\\&apos;", s)
    return s
  }
  function secs(ms) { return sprintf("%d.%03d", int(ms / 1000), ms % 1000) }
  function why(s) { printf "ci-verdicts-junit: %s: %s\n", leg, s > "/dev/stderr"; partial = 1 }
  function done_file() {
    if (file == "") return
    if (!has_exit) {
      why(file " has no TESTVERDICT-EXIT line")
      # The shard still wrote a file: its number is in the name, verdicts-<leg>-<shard>.tsv.
      n = file; sub(/\.tsv$/, "", n); sub(/.*-/, "", n)
      if (n ~ /^[0-9]+$/) seen[n + 0] = 1
    }
    if (!has_end)  why(file " has no TESTVERDICT-END line")
    if (has_exit && rc != 0 && !bad)
      why(file ": lein test exited " rc " with no failure or error recorded")
  }
  BEGIN { severity["skip"] = 1; severity["pass"] = 2; severity["error"] = 3; severity["fail"] = 4 }
  FNR == 1 { done_file(); file = FILENAME; has_exit = 0; has_end = 0; bad = 0; rc = "" }
  $1 == "TESTVERDICT-END" { has_end = 1; next }
  $1 == "TESTVERDICT-EXIT" && NF == 4 {
    has_exit = 1; rc = $2 + 0
    seen[$3 + 0] = 1
    if (of == "") of = $4 + 0
    else if (of != $4 + 0) why(file " says " $4 " shards where another file says " of)
    next
  }
  $1 == "TESTVERDICT" && NF == 4 && $3 ~ /^(pass|fail|error|skip)$/ && $4 ~ /^[0-9]+$/ {
    i = index($2, "/")
    if (i < 2) next
    ns = substr($2, 1, i - 1); name = substr($2, i + 1)
    if ($3 == "fail" || $3 == "error") bad = 1
    if (!(ns in nk)) order[++nns] = ns
    k = ns SUBSEP name
    if (!(k in runs)) { names[ns, ++nk[ns]] = name; rank[k] = 0 }
    dur[k, ++runs[k]] = $4 + 0
    if (severity[$3] > rank[k]) { rank[k] = severity[$3]; outcome[k] = $3 }
    next
  }
  # The middle of the case times, the lower of the two middles for an even count.
  function median(k,    n, i, j, x, d) {
    n = runs[k]
    for (i = 1; i <= n; i++) d[i] = dur[k, i]
    for (i = 2; i <= n; i++) {
      x = d[i]
      for (j = i - 1; j >= 1 && d[j] > x; j--) d[j + 1] = d[j]
      d[j + 1] = x
    }
    return d[int((n + 1) / 2)]
  }
  END {
    done_file()
    for (s = 1; s <= of; s++) if (!(s in seen)) why("shard " s " of " of " has no verdict file")
    for (k = 1; k <= nns; k++) {
      ns = order[k]
      for (j = 1; j <= nk[ns]; j++) {
        name = names[ns, j]; c = ns SUBSEP name; t = median(c); o = outcome[c]
        tests[ns]++; ms[ns] += t
        if (o == "fail")       { failures[ns]++; body = "<failure/>" }
        else if (o == "error") { errors[ns]++;   body = "<error/>" }
        else if (o == "skip")  { skipped[ns]++;  body = "<skipped/>" }
        else body = ""
        cases[ns] = cases[ns] sprintf("    <testcase classname=\"%s\" name=\"%s\" time=\"%s\">%s</testcase>\n",
                                      esc(ns), esc(name), secs(t), body)
      }
    }
    printf "<?xml version=\"1.0\" encoding=\"UTF-8\"?>\n<testsuites>\n" > out
    for (k = 1; k <= nns; k++) {
      ns = order[k]
      printf "  <testsuite name=\"%s\" tests=\"%d\" failures=\"%d\" errors=\"%d\" skipped=\"%d\" time=\"%s\">\n%s  </testsuite>\n",
             esc(ns), tests[ns], failures[ns], errors[ns], skipped[ns], secs(ms[ns]), cases[ns] > out
    }
    printf "</testsuites>\n" > out
    close(out)
    print (partial ? "partial" : "full")
  }
' "${files[@]}"
exit
}
