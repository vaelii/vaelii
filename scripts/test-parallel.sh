#!/usr/bin/env bash
# The suite across N JVMs instead of one.
#
# The test stage is `lein gate`'s long pole — 395s of a ~490s `:default` run — and it is
# one JVM walking 187 namespaces in sequence.  Splitting it is safe for one reason:
# **the in-memory registry is per-JVM**, so two runs over the same space number do not
# collide (docs/storage.md).  Each shard is its own `lein test`, its own KB registry,
# its own `:once` fixtures and its own net-neutrality baseline; nothing crosses.
#
# What this does NOT do, and must not:
#
#   - **Split a namespace.**  A shard is a whole number of namespaces, because a
#     `:once` fixture is what several tests in one file share.
#   - **Put two durable shards over one directory.**  They would collide on the
#     single-writer lock, so each shard of a `VAELII_TEST_BACKEND` with a durable half
#     gets its own `vaelii.disk.dir` under the run directory.
#   - **Hide a failure.**  Every shard's exit status is read from a marker the shard
#     itself echoes, never from a pipeline (`lein test | tee` reports `tee`).  The
#     aggregate is red if any shard is.
#
# Balance comes from measured time, not guesswork: each run averages how long every
# namespace took into `logs/test-timings.tsv`, and the next run bin-packs
# longest-first into the emptiest shard.  A namespace with no local figure takes its
# CI weight (scripts/ci-test-weights-memory.tsv, or -all.tsv under `:all`) scaled to
# local time, and one with neither takes the mean.
#
# Usage:
#   scripts/test-parallel.sh                 # :default, jobs from scripts/lib/slots.sh (suite_shards)
#   scripts/test-parallel.sh :all            # the ^:slow tests too
#   scripts/test-parallel.sh --jobs 4        # a fixed shard count
#   scripts/test-parallel.sh :all --jobs 6
#
# On a terminal it prints a title rule, a live row per shard and a coloured verdict
# (scripts/lib/ui.sh).  Off one, its stdout is the plain lines `lein gate`, deep.yml and
# the ledger read: the `running N namespaces` banner, `Ran N tests containing M
# assertions.` and `N failures, M errors.`.
{ # one brace group, read whole before it runs: scripts/lint-shellcheck.sh says why
set -uo pipefail

cd "$(dirname "$0")/.." || exit 1

# what the shards are a verdict about — the header line, and the first line of every
# shard log
# shellcheck source=scripts/lib/revision.sh
. scripts/lib/revision.sh
# one row in `logs/runs.tsv` per run: the revision, the clock, the totals and the
# verdict, so "which revision did the suite last pass at" is one file to read
# rather than a dozen `logs/gate/run-*` directories
# shellcheck source=scripts/lib/runlog.sh
. scripts/lib/runlog.sh
# the default shard count, shared with test-matrix.sh so the rule cannot drift
# shellcheck source=scripts/lib/slots.sh
. scripts/lib/slots.sh
# the per-namespace clock each shard's output passes through
# shellcheck source=scripts/lib/ns-timings.sh
. scripts/lib/ns-timings.sh
# shellcheck source=scripts/lib/ui.sh
. scripts/lib/ui.sh
# shellcheck source=scripts/lib/shard-rows.sh
. scripts/lib/shard-rows.sh

# Logs and scratch are **per run**; the timings are **per checkout**.  `gate.sh` hands
# this a fresh `logs/gate/run-<pid>` so two `lein gate` runs in one working tree cannot read
# each other's shard logs.  The timings are feedback for the *next* run, so every run
# in this checkout shares one file, under `logs/` beside `logs/runs.tsv`: `lein jar`,
# `lein install` and `lein clean` empty `target/`, and a run after one of them would
# pack its shards from no measurement.
OUT="${VAELII_GATE_OUT:-logs/gate}"
TIMINGS="${VAELII_GATE_TIMINGS:-logs/test-timings.tsv}"
CI_WEIGHTS=scripts/ci-test-weights-memory.tsv

selector=":default"
jobs=""
# `--tty` / `--no-tty` come from the `lein test-parallel` alias, which reads leiningen's
# `System/console`: lein-shell pipes this script's stdout, so `-t 1` cannot say whether a
# terminal is watching.
IS_TTY=0; [[ -t 1 ]] && IS_TTY=1
while [[ $# -gt 0 ]]; do
  case "$1" in
    --tty)    IS_TTY=1; shift ;;
    --no-tty) IS_TTY=0; shift ;;
    :*)       selector="$1"; shift ;;
    --jobs)   [[ $# -ge 2 ]] || { echo "test-parallel: --jobs needs a value" >&2; exit 2; }
              jobs="$2"; shift 2 ;;
    --jobs=*) jobs="${1#--jobs=}"; shift ;;
    *) echo "test-parallel: unknown argument $1" >&2; exit 2 ;;
  esac
done

[[ "$selector" == ":all" ]] && CI_WEIGHTS=scripts/ci-test-weights-all.tsv

color=0; ui_color_wanted "$IS_TTY" && color=1
ui_init "$color"
LIVE=0; (( IS_TTY && color )) && LIVE=1
COLS=$(ui_cols); (( COLS > 110 )) && COLS=110

durable=0
case "${VAELII_TEST_BACKEND:-memory}" in disk-*) durable=1 ;; esac

# A sharded suite holds one of the box's gate slots while its shards run (scripts/lib/slots.sh).
# Under `lein gate`, gate.sh holds it and exports GATE_SLOT; any other run takes its own here,
# before the shard count below reads the box.
own_slot=0
if [[ -z "${GATE_SLOT:-}" ]]; then
  slot_cmd=(lein test-parallel "$selector"); [[ -n "$jobs" ]] && slot_cmd+=(--jobs "$jobs")
  gate_slot_take "${slot_cmd[@]}" || exit $?
  own_slot=1
fi
# Every exit, ^C included, shows the cursor the live frame (`ui_watch`) hides and releases
# a slot and `mem-admit` this run took.
# shellcheck disable=SC2329  # runs from the EXIT trap
on_exit() {
  (( LIVE )) && printf '\033[?25h'
  (( own_slot )) && gate_slot_release
  memory_admit_release
  return 0
}
trap on_exit EXIT
# From the memory read below until the shards' JVMs run (scripts/lib/slots.sh).
memory_admit_take lein test-parallel "$selector" || exit $?

# The box's free slots, within one suite's bounds (scripts/lib/slots.sh): an idle REPL or
# server counts as a running JVM, and one shard takes the suite past 50 minutes.
[[ -n "$jobs" ]] || jobs=$(suite_shards)
# A count named with --jobs or GATE_JOBS is held to the memory term as well.
admits=$(memory_slots "$(running_vaelii_jvms)")
bound=$(memory_bound "$jobs" "$admits")
if (( bound < jobs )); then
  echo "${U_WARN}test-parallel: memory admits $admits more test JVM(s) of $(( $(test_jvm_kib) / 1048576 )) GiB (scripts/lib/slots.sh); running $bound shard(s), not $jobs${U_OFF}" >&2
  jobs=$bound
fi

mkdir -p "$OUT" || exit 1
# The revision the shards are about, read BEFORE the first JVM boots: a sharded
# suite is minutes long on a checkout several writers work in, and a verdict
# credited to whatever landed while it ran is a verdict about no tree at all.
runlog_start
# the timings live outside `$OUT`, so their own parent may not exist yet on a fresh
# checkout
mkdir -p "$(dirname "$TIMINGS")" || exit 1

# ---- the namespaces ---------------------------------------------------------
# `_test.clj` only: `world.clj`, `test_util.clj` and friends are support code that
# declares no tests, and naming one would only cost a load.
namespaces=()
while IFS= read -r f; do
  ns="${f#test/}"; ns="${ns%.clj}"; ns="${ns//\//.}"; ns="${ns//_/-}"
  namespaces+=("$ns")
done < <(find test -name '*_test.clj' | sort)

n=${#namespaces[@]}
if [[ $n -eq 0 ]]; then echo "test-parallel: no test namespaces found" >&2; exit 2; fi
[[ $jobs -gt $n ]] && jobs=$n

# ---- bin-pack ---------------------------------------------------------------
# Longest-processing-time-first: sort by the averaged duration descending, and hand each
# namespace to whichever shard is currently lightest.  This is the standard 4/3-optimal
# greedy, and on this suite it matters — the spread between the heaviest namespace and
# the median is large enough that round-robin leaves one shard running alone at the end.
#
# `test.assign` keeps the split, `shard<TAB>namespace<TAB>predicted seconds`, and each
# shard's `test.timing-<b>.tsv` gets a row as each of its namespaces ends.  Both stay
# in the run directory: vaelii-top reads them for how far through its predicted
# seconds a shard is (vaelii-tools: vaelii-top/src/vtop/live.py).
assign_out="$OUT/test.assign"
rm -f "$OUT"/test.timing-*.tsv
awk -v jobs="$jobs" -v timings="$TIMINGS" -v ci="$CI_WEIGHTS" '
  BEGIN {
    while ((getline line < timings) > 0) {
      split(line, f, "\t"); if (f[1] != "") secs[f[1]] = f[2] + 0
    }
    close(timings)
    while ((getline line < ci) > 0) {
      if (line ~ /^#/) continue
      split(line, f, "\t"); if (f[1] != "") cis[f[1]] = f[2] + 0
    }
    close(ci)
  }
  { ns[NR] = $0; w[NR] = (ns[NR] in secs) ? secs[ns[NR]] : -1 }
  END {
    # A namespace with no local figure takes its CI weight times the ratio of local
    # to CI time over the namespaces both name; one with neither takes the local
    # mean, so a new test is not always packed last.
    lsum = 0; csum = 0; total = 0; known = 0
    for (i = 1; i <= NR; i++) if (w[i] >= 0) {
      total += w[i]; known++
      if (ns[i] in cis) { lsum += w[i]; csum += cis[ns[i]] }
    }
    scale = (csum > 0) ? lsum / csum : 1
    for (i = 1; i <= NR; i++) if (w[i] < 0 && (ns[i] in cis)) { w[i] = cis[ns[i]] * scale; total += w[i]; known++ }
    mean = (known > 0) ? total / known : 1
    for (i = 1; i <= NR; i++) if (w[i] < 0) w[i] = mean

    # selection sort by weight desc (NR is small; keeping this dependency-free)
    for (i = 1; i <= NR; i++) order[i] = i
    for (i = 1; i <= NR; i++)
      for (j = i + 1; j <= NR; j++)
        if (w[order[j]] > w[order[i]]) { t = order[i]; order[i] = order[j]; order[j] = t }

    for (b = 1; b <= jobs; b++) { load[b] = 0; m[b] = 0 }
    for (k = 1; k <= NR; k++) {
      idx = order[k]; light = 1
      for (b = 2; b <= jobs; b++) if (load[b] < load[light]) light = b
      load[light] += w[idx]
      mine[light, ++m[light]] = idx
    }

    # Each shard runs its namespaces lightest, heaviest, second lightest, second
    # heaviest, and so on, so the runtime is spread evenly over the run.
    for (b = 1; b <= jobs; b++) {
      hi = 1
      for (lo = m[b]; lo >= hi; lo--) {
        idx = mine[b, lo]; printf "%d\t%s\t%.2f\n", b, ns[idx], w[idx]
        if (hi < lo) { idx = mine[b, hi++]; printf "%d\t%s\t%.2f\n", b, ns[idx], w[idx] }
      }
    }
  }
' <(printf '%s\n' "${namespaces[@]}") > "$assign_out"

if (( LIVE )); then
  printf '%s\n' "$(ui_rule "$COLS" test-parallel "$n namespaces · $selector · $jobs shard(s) · $(revision_brief)")"
  printf '   %slogs in %s%s\n' "$U_MUTED" "$OUT" "$U_OFF"
else
  echo "running $n namespaces at $selector across $jobs shard(s) — $(revision_line) — logs in $OUT"
fi
# The same facts into the run directory, for a reader watching this run go.  The
# shard logs carry the revision header but not the selector or the shard count,
# and a bare `lein test-parallel` writes no other file here — `gate.sh` captures
# this stdout into `test.log`, and a run outside `lein gate` captures nothing.  So
# a watcher had nothing to read the plan off (vaelii-tools: vaelii-top/src/vtop/live.py).
# A `shard-<b>` row per shard gives its namespace count: the split is by time, so
# the counts are uneven.
{
  printf 'selector\t%s\nshards\t%d\nnamespaces\t%d\n' "$selector" "$jobs" "$n"
  awk -F'\t' -v jobs="$jobs" '{ c[$1]++ } END { for (b = 1; b <= jobs; b++) printf "shard-%d\t%d\n", b, c[b] }' "$assign_out"
} > "$OUT/test.plan" 2>/dev/null || true

# ---- the live frame ---------------------------------------------------------
# shards_frame paints a row per shard and a total under them: the namespaces finished, the
# time, the slowest shard's estimate of the time left and the tests failing so far.
# shellcheck disable=SC2329  # runs through ui_watch's "$@"
shards_frame() {
  local b log dn=0 bad=0 v
  FRAME_TICK=$((FRAME_TICK + 1))
  for ((b = 1; b <= jobs; b++)); do
    log="$OUT/test.shard-$b.log"
    [[ -f "$log" ]] || continue
    [[ -z "${SHARD_END[b]:-}" ]] && shard_done "$OUT" "$b" && SHARD_END[b]=$SECONDS
    ui_paint "$(shard_row "$OUT" "$b" "$t0" "${SHARD_END[b]:-$SECONDS}")"
    v=$(wc -l 2>/dev/null <"$OUT/test.timing-$b.tsv"); dn=$((dn + ${v:-0}))
  done
  bad=$(cat "$OUT"/test.shard-*.log 2>/dev/null | grep -aoE '^lein test :only [^ ]+' | sort -u | wc -l | tr -d ' ')
  v="$dn/$n namespaces · $(ui_dur $((SECONDS - t0)))"
  (( bad > 0 )) && v+=" · $bad failing"
  ui_paint "  $(ui_nums "$v")"
}
FRAME_TICK=0

# ---- run --------------------------------------------------------------------
t0=$SECONDS
pids=(); shard_logs=()
for ((b = 1; b <= jobs; b++)); do
  shard_ns=()
  while IFS= read -r ns; do shard_ns+=("$ns"); done < <(awk -F'\t' -v b="$b" '$1==b {print $2}' "$assign_out")
  [[ ${#shard_ns[@]} -eq 0 ]] && continue

  log="$OUT/test.shard-$b.log"; timing="$OUT/test.timing-$b.tsv"
  shard_logs+=("$log")
  # The status comes from the marker the shard echoes, never from the pipeline: `tee`
  # exits 0 over a red suite, which is exactly how a green `lein gate` run hides one.
  # Namespaces first, THEN the selector: `split-selectors` splits leiningen's argv on
  # the first keyword and hands everything after a selector to that selector as its
  # own arguments — so `lein test :default <ns>` calls the `:default` predicate with
  # the namespace as a second argument and dies on arity, rather than filtering by it.
  revision_header "shard $b" > "$log"
  (
    diskdir="$OUT/test.disk-$b"
    if [[ $durable -eq 1 ]]; then
      rm -rf "$diskdir"
      export JVM_OPTS="${JVM_OPTS:+$JVM_OPTS }-Dvaelii.disk.dir=$diskdir"
    fi
    { lein test "${shard_ns[@]}" "$selector"; echo "SHARD-EXIT:$?"; } 2>&1 \
      | tee -a "$log" \
      | ns_timings "$timing" > /dev/null
    [[ $durable -eq 1 ]] && rm -rf "$diskdir"
  ) &
  pids+=("$!")
done
memory_admit_settle "${pids[@]}"

if (( LIVE )); then
  SHARD_END=()
  ui_watch "$(IFS=,; echo "${pids[*]}")" shards_frame
fi
for p in "${pids[@]}"; do wait "$p"; done
elapsed=$((SECONDS - t0))
if (( LIVE )); then
  for ((b = 1; b <= jobs; b++)); do
    [[ -f "$OUT/test.shard-$b.log" ]] && printf '%s\n' "$(shard_row "$OUT" "$b" "$t0" "${SHARD_END[b]:-$SECONDS}")"
  done
fi

# ---- timings for the next run ----------------------------------------------
# This run's figures go into the previous ones as a moving average (`ns_timings_average`);
# a namespace a killed shard never finished keeps its previous figure.
for ((b = 1; b <= jobs; b++)); do
  [[ -f "$OUT/test.timing-$b.tsv" ]] && cat "$OUT/test.timing-$b.tsv"
done > "$OUT/test.timings.tsv"
ns_timings_average "$TIMINGS" "$OUT/test.timings.tsv" > "$TIMINGS.$$.new" \
  && mv "$TIMINGS.$$.new" "$TIMINGS"

# ---- aggregate --------------------------------------------------------------
# Summed, not eyeballed: the whole point of sharding is that no single log carries the
# suite's totals any more, and a missing shard has to read as a failure.
tests=0; assertions=0; failures=0; errors=0; bad=0; missing=()
for log in "${shard_logs[@]}"; do
  if ! grep -q '^SHARD-EXIT:' "$log"; then missing+=("$log"); bad=1; continue; fi
  grep -q '^SHARD-EXIT:0$' "$log" || bad=1
  while IFS= read -r line; do
    t=$(echo "$line" | sed -n 's/^Ran \([0-9]*\) tests containing \([0-9]*\) assertions.*/\1 \2/p')
    [[ -n "$t" ]] && { tests=$((tests + ${t% *})); assertions=$((assertions + ${t#* })); }
  done < <(grep '^Ran .* tests containing' "$log")
  while IFS= read -r line; do
    f=$(echo "$line" | sed -n 's/^\([0-9]*\) failures, \([0-9]*\) errors.*/\1 \2/p')
    [[ -n "$f" ]] && { failures=$((failures + ${f% *})); errors=$((errors + ${f#* })); }
  done < <(grep '^[0-9]* failures, [0-9]* errors' "$log")
done

verdict_col="$U_OK"; [[ $bad -ne 0 || $failures -ne 0 || $errors -ne 0 ]] && verdict_col="$U_ERR"
if (( LIVE )); then
  printf '%s\n' "$(ui_rule "$COLS" "" "$(ui_dur "$elapsed")")"
  printf '%s\n' "$(ui_nums "Ran $tests tests containing $assertions assertions." "$U_INK")"
  printf '%s\n' "$(ui_nums "$failures failures, $errors errors." "$verdict_col")"
else
  echo
  printf 'Ran %d tests containing %d assertions.\n' "$tests" "$assertions"
  printf '%d failures, %d errors.\n' "$failures" "$errors"
  printf 'across %d shard(s) in %ds\n' "${#shard_logs[@]}" "$elapsed"
fi

if [[ ${#missing[@]} -gt 0 ]]; then
  printf '%sshard(s) produced no exit marker (killed?): %s%s\n' "$U_ERR" "${missing[*]}" "$U_OFF" >&2
fi

# The ledger row.  The selector is the `variant` column and not part of the kind,
# because a `:default` suite and an `:all` suite are different verdicts: the row
# for one must not read as the last run of the other.  A shard with no exit
# marker was killed, so that run is `interrupted` rather than failed — it reached
# no verdict, and a ledger that called it a failure would send somebody looking
# for a test that never ran.
suite_summary=$(printf '%d tests, %d assertions, %d failures, %d errors, %d shard(s)' \
                  "$tests" "$assertions" "$failures" "$errors" "${#shard_logs[@]}")
if [[ ${#missing[@]} -gt 0 ]]; then
  runlog_record test "$selector" interrupted "$suite_summary" "$OUT"
elif [[ $bad -ne 0 || $failures -ne 0 || $errors -ne 0 ]]; then
  runlog_record test "$selector" failed "$suite_summary" "$OUT"
else
  runlog_record test "$selector" passed "$suite_summary" "$OUT"
fi

if [[ $bad -ne 0 || $failures -ne 0 || $errors -ne 0 ]]; then
  echo
  echo "${U_BOLD}${U_ERR}failing tests:${U_OFF}"
  grep -h -A3 '^\(FAIL\|ERROR\) in' "${shard_logs[@]}" 2>/dev/null | head -n 120 \
    | sed -E "s/^(FAIL|ERROR) in/${U_ERR}&${U_OFF}/"
  # One rerun line per failing test, on every run. The FAIL blocks above name a file
  # and line but not the namespace. In a CI job log, these lines are the only record
  # of which `ns/var` failed.
  echo
  grep -haoE '^lein test :only [^ ]+' "${shard_logs[@]}" 2>/dev/null | sort -u \
    | sed "s/^/  ${U_ACC}/; s/\$/${U_OFF}/"
  (( LIVE )) && printf '%s✗ test-parallel failed%s\n' "$U_BOLD$U_ERR" "$U_OFF"
  exit 1
fi
(( LIVE )) && printf '%s✓ test-parallel passed%s\n' "$U_BOLD$U_OK" "$U_OFF"
exit 0
}
