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
# one `<testcase>` per verdict line with its time in seconds.  A `<failure/>`, `<error/>`
# or `<skipped/>` child gives the outcome.  The script prints `full` or `partial` on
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
    if (!has_exit) why(file " has no TESTVERDICT-EXIT line")
    if (!has_end)  why(file " has no TESTVERDICT-END line")
    if (has_exit && rc != 0 && !bad)
      why(file ": lein test exited " rc " with no failure or error recorded")
  }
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
    if (!(ns in tests)) order[++nns] = ns
    tests[ns]++; ms[ns] += $4
    if ($3 == "fail")  { failures[ns]++; bad = 1; body = "<failure/>" }
    else if ($3 == "error") { errors[ns]++; bad = 1; body = "<error/>" }
    else if ($3 == "skip")  { skipped[ns]++; body = "<skipped/>" }
    else body = ""
    cases[ns] = cases[ns] sprintf("    <testcase classname=\"%s\" name=\"%s\" time=\"%s\">%s</testcase>\n",
                                  esc(ns), esc(name), secs($4), body)
    next
  }
  END {
    done_file()
    for (s = 1; s <= of; s++) if (!(s in seen)) why("shard " s " of " of " has no verdict file")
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
