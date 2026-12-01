#!/usr/bin/env bash
# scripts/perf.sh — `lein perf`: the scaling checks, with their report kept.
#
# The checks themselves are `vaelii.bench.perf`, and this adds nothing to what
# they judge.  What it adds is the RECORD: the report goes to
# `logs/perf/run-<pid>.log`, `logs/perf/latest` points at the newest, and one row
# lands in `logs/runs.tsv` naming the revision, the clock and the verdict
# (scripts/lib/runlog.sh).
#
# WHY A WRAPPER AND NOT A CALL INSIDE THE HARNESS.  One ledger writer, in shell,
# read by every runner — `lein lint`, the suite, the matrix and this.  A second
# copy in Clojure would be a second spelling of the row format, and the two would
# drift silently, because nothing compares a TSV against another language's idea
# of it.  The cost is one extra leiningen boot (~1s against a stage of about an hour).
#
# Arguments pass straight through, so `lein perf --quick`, `lein perf --only
# <name>[,<name>…]` and `lein perf --tolerance <x>` are unchanged.  `--owed`, `-n` and
# `--reach` are this wrapper's own (below).
#
# `2>&1` merges the harness's stderr into the log, which is where its markers live
# (`perf-plan`, `perf-start`, `perf-progress`; scripts/lib/perf-report.sh lists them).
# On a terminal this script draws them as a live frame: the run's gauge, its estimate of
# the time left, the check each worker JVM holds, a failing check at the top and the
# newest verdicts.  The run closes
# with perf-report.sh's digest and the verdict, and the full report stays in the log.  Off
# a terminal the log is printed as it is written.  `lein gate`'s perf stage draws the same
# frame from the same log.
#
# Exit: the harness's own status — 0 when every check passed, 1 on a regression,
# 2 on a bad argument.
{ # one brace group, read whole before it runs: scripts/lint-shellcheck.sh says why
set -uo pipefail

ROOT="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
cd "$ROOT" || exit 1

# shellcheck source=scripts/lib/runlog.sh
. "$ROOT/scripts/lib/runlog.sh"

# `--owed[=<ref>]` runs the checks the change since <ref> reaches, read off
# scripts/perf-owed.py, and `-n` prints them and the code selecting each without running.
# The ref defaults to the merge base with the upstream branch.
OWED=0; OWED_BASE=(); DRY=0; REACH=0; PASS=()
# `--tty` / `--no-tty` come from the `lein perf` alias, which reads leiningen's
# `System/console`: lein-shell pipes this script's stdout, so `-t 1` cannot say whether a
# terminal is watching.  Run directly, `-t 1` answers.
IS_TTY=0; [[ -t 1 ]] && IS_TTY=1
for a in "$@"; do
  case "$a" in
    --tty)    IS_TTY=1 ;;
    --no-tty) IS_TTY=0 ;;
    --owed)   OWED=1 ;;
    --owed=*) OWED=1; OWED_BASE=(--base "${a#--owed=}") ;;
    -n)       DRY=1 ;;
    --reach)  REACH=1 ;;
    *)        PASS+=("$a") ;;
  esac
done
# the two terminal flags are this wrapper's alone; every other argument passes on
ARGS=()
for a in "$@"; do case "$a" in --tty|--no-tty) ;; *) ARGS+=("$a") ;; esac; done
set -- ${ARGS[@]+"${ARGS[@]}"}
if (( OWED )); then
  (( DRY )) && exec python3 scripts/perf-owed.py ${OWED_BASE[@]+"${OWED_BASE[@]}"} --why
  sel=$(python3 scripts/perf-owed.py ${OWED_BASE[@]+"${OWED_BASE[@]}"} --kind checks) || exit 2
  case "$sel" in
    "")  echo "lein perf --owed: the change owes no check"; exit 0 ;;
    all) set -- ${PASS[@]+"${PASS[@]}"} ;;
    *)   set -- --only "$sel" ${PASS[@]+"${PASS[@]}"} ;;
  esac
fi

# `--reach` writes the reach map and the line map scripts/perf-owed.py reads, into the
# clone's shared git directory, so every worktree of the clone reads the same maps.  It
# runs each check at both sizes and each perf-ab probe once under the JaCoCo agent
# (bench/vaelii/bench/reach.clj).
if (( REACH )); then
  # shellcheck source=scripts/lib/slots.sh
  . "$ROOT/scripts/lib/slots.sh"
  require_primary "lein perf --reach"
  perf_lock_take lein perf --reach
  MAP="$(git rev-parse --path-format=absolute --git-common-dir)/vaelii-perf/reach.tsv"
  LOG="logs/perf/reach-$$.log"
  mkdir -p logs/perf || exit 1
  runlog_start
  revision_header "perf reach" >"$LOG"
  # The agent writes each class it instruments here (project.clj's `:reach`), and a class
  # an earlier run wrote carries another revision's line numbers.
  rm -rf target/reach-classes
  lein with-profile +bench,+reach run -m vaelii.bench.reach "$MAP" "$(revision_hash)" \
    "$(revision_dirty)" 2>&1 | tee -a "$LOG"
  rc=${PIPESTATUS[0]}
  summary=$(grep -E '^[0-9]+ target\(s\)' "$LOG" | tail -1)
  if [[ -n "$summary" ]]; then
    [[ $rc -eq 0 ]] && state=passed || state=failed
    runlog_record perf reach "$state" "$summary" "$LOG"
  fi
  exit "$rc"
fi

# `--list` prints the checks' names and claims, measures nothing, runs anywhere and
# writes no log or ledger row.  A worktree runs `lein gate`, and `lein perf` only with
# `--only` (scripts/lib/slots.sh says why).
case " $* " in
  *" --list "*) exec lein with-profile +bench run -m vaelii.bench.perf "$@" ;;
esac
# shellcheck source=scripts/lib/slots.sh
. "$ROOT/scripts/lib/slots.sh"
case " $* " in
  *" --only "*) ;;
  *) require_primary "lein perf without --only" ;;
esac
perf_lock_take lein perf "$@"

PERF_ROOT="logs/perf"
LOG="$PERF_ROOT/run-$$.log"
mkdir -p "$PERF_ROOT" || exit 1

# shellcheck source=scripts/lib/ui.sh
. "$ROOT/scripts/lib/ui.sh"
# shellcheck source=scripts/lib/perf-report.sh
. "$ROOT/scripts/lib/perf-report.sh"
color=0; ui_color_wanted "$IS_TTY" && color=1
ui_init "$color"
COLS=$(ui_cols); (( COLS > 110 )) && COLS=110

runlog_start
revision_header perf >"$LOG"
if (( IS_TTY && color )); then
  # The harness stays in the foreground, so ^C reaches its JVM as it always has; the
  # frame repaints beside it in the background and erases itself on the TERM below.
  printf '%s\n' "$(ui_rule "$COLS" "lein perf" "$(revision_brief)")"
  printf '   %slog %s%s\n' "$U_MUTED" "$LOG" "$U_OFF"
  ui_follow perf_frame "$LOG" "$SECONDS" & frame_pid=$!
  # The trap replaces perf_lock_take's, so it releases the perf lock itself.
  trap 'kill "$frame_pid" 2>/dev/null; wait "$frame_pid" 2>/dev/null; printf "\033[?25h"; perf_lock_release' EXIT
  lein with-profile +bench run -m vaelii.bench.perf "$@" >>"$LOG" 2>&1
  rc=$?
  kill "$frame_pid" 2>/dev/null; wait "$frame_pid" 2>/dev/null
  perf_digest "$LOG" "   "
  perf_verdict "$LOG"
  printf '   %sfull report in %s%s\n' "$U_MUTED" "$LOG" "$U_OFF"
else
  # `${PIPESTATUS[0]}`, not `$?`: a pipeline reports `tee`'s status, and a perf check
  # that reports `tee`'s status checks nothing.
  lein with-profile +bench run -m vaelii.bench.perf "$@" 2>&1 | tee -a "$LOG"
  rc=${PIPESTATUS[0]}
fi
perf_timings_save "$LOG"

ln -sfn "$(basename "$LOG")" "$PERF_ROOT/latest" 2>/dev/null || true
runlog_prune "$PERF_ROOT" "${PERF_KEEP_RUNS:-40}"

# The harness's own closing line is the summary — `N check(s) ok…` or `N of M
# checks REGRESSED: …`.  Read back out of the log rather than recomputed here,
# so this file states no count of its own to go stale (scripts/gate.sh's rule).
verdict=$(ui_strip "$LOG" \
            | grep -E '^[0-9]+ (check\(s\) ok|of [0-9]+ checks REGRESSED)' | tail -1)

# NO VERDICT LINE, NO ROW.  The harness prints one on every run it completes,
# pass or fail, so its absence means this was not a run: a refused argument
# (`--only <no such check>` exits 2 before anything is measured), a ^C, a JVM
# that died.  A ledger row for one of those would read as a failing perf check
# at this revision and send somebody looking for a regression nobody caused.
if [[ -n "$verdict" ]]; then
  [[ $rc -eq 0 ]] && state=passed || state=failed
  runlog_record perf - "$state" "$verdict" "$LOG"
fi
exit "$rc"
}
