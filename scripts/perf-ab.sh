#!/usr/bin/env bash
# scripts/perf-ab.sh — `lein perf-ab <base-rev>`: the working tree against an older
# revision, in absolute time, on this machine and this JDK.
#
# `lein perf` judges the growth of a cost between two sizes, so a cost added to every
# operation moves both readings and passes; `test/vaelii/assert_cost_test.clj` counts
# index operations, so a slower operation that reads no more of the index passes too.
# This is the check for that class: the probes in `vaelii.bench.ab`, run in fresh JVMs
# alternating base and head, and judged by the paired ratio head/base.
#
# The base is `git archive`d into `testbench/perf-ab/<hash>/` (kept for the next run)
# and the head's `bench/vaelii/bench/ab.clj` is copied over its own, so both sides time
# the same probe code.  The pair order alternates per rep, so a drift in machine load
# lands on both sides.
#
#   lein perf-ab <base-rev> [--reps N] [--first-rep K] [--threshold X] [--only probe,probe | --owed]
#   lein perf-ab --judge [--threshold X] <rows.tsv>…
#
# `--owed` runs the probes the change from the base to the working tree reaches, read off
# scripts/perf-owed.py, and exits 0 having run nothing when it reaches none.
#
# The reps are numbered K to K+N-1 (`--first-rep`, default 1), and an odd rep runs the
# base first.  Each run writes its rows to `logs/perf-ab/run-<pid>.tsv`, one per rep, side
# and probe.  `--judge` runs nothing and judges the rows of the files it is given, so
# reps run on several machines with distinct K are judged as one run:
# .github/workflows/perf.yml runs one rep per runner that way.
#
# On a terminal the run prints a title rule, a row per finished rep, and a live row for
# the JVM running: its rep, side and probe, and the run's clock.  Off a terminal it prints
# the log header and a `perf-progress` line per rep to stderr.  The table and the verdict line
# read the same either way, coloured on a terminal.
#
# A probe REGRESSED when its median paired ratio exceeds the threshold (default 1.25)
# and every pair but at most one reads above 1.  Exit: 0 clean, 1 on a regression,
# 2 on a bad argument, 3 when a JVM stopped before printing its rows.
{ # one brace group, read whole before it runs: scripts/lint-shellcheck.sh says why
set -uo pipefail

ROOT="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
cd "$ROOT" || exit 1

# shellcheck source=scripts/lib/runlog.sh
. "$ROOT/scripts/lib/runlog.sh"
# shellcheck source=scripts/lib/slots.sh
. "$ROOT/scripts/lib/slots.sh"
# shellcheck source=scripts/lib/ui.sh
. "$ROOT/scripts/lib/ui.sh"

# `--tty` / `--no-tty` come from the `lein perf-ab` alias: lein-shell pipes this script's
# stdout, so `-t 1` cannot say whether a terminal is watching (scripts/perf.sh).
IS_TTY=0; [[ -t 1 ]] && IS_TTY=1
ARGS=()
for a in "$@"; do
  case "$a" in --tty) IS_TTY=1 ;; --no-tty) IS_TTY=0 ;; *) ARGS+=("$a") ;; esac
done
set -- ${ARGS[@]+"${ARGS[@]}"}
color=0; ui_color_wanted "$IS_TTY" && color=1
ui_init "$color"
LIVE=0; (( IS_TTY && color )) && LIVE=1
COLS=$(ui_cols); (( COLS > 110 )) && COLS=110

usage() {
  echo "usage: lein perf-ab <base-rev> [--reps N] [--first-rep K] [--threshold X] [--only a,b | --owed]" >&2
  echo "       lein perf-ab --judge [--threshold X] <rows.tsv>…" >&2
  exit 2
}

# judge <threshold> <rows.tsv>…: the table and the verdict line, over every file's rows.
judge() {
  python3 - "$@" <<'PY'
import sys, statistics as st
thr = float(sys.argv[1])
rows = [l.split("\t") for f in sys.argv[2:] for l in open(f).read().splitlines()]
by = {}
for rep, side, probe, ms in rows:
    by.setdefault(probe, {}).setdefault(rep, {})[side] = float(ms)
bad = []
print(f"\n{'probe':16} {'base ms':>10} {'head ms':>10} {'head/base':>10}  pairs slower")
for probe, reps in by.items():
    pairs = [(r["base"], r["head"]) for r in reps.values() if "base" in r and "head" in r]
    ratios = [h / b for b, h in pairs]
    med = st.median(ratios)
    slower = sum(x > 1 for x in ratios)
    verdict = ""
    if med > thr and slower >= len(ratios) - 1:
        verdict = "REGRESSED"; bad.append(probe)
    elif med < 1 / thr and slower <= 1:
        verdict = "faster"
    print(f"{probe:16} {st.median(b for b, _ in pairs):10.3f} {st.median(h for _, h in pairs):10.3f}"
          f" {med:9.2f}x  {slower}/{len(ratios)}  {verdict}")
print()
print(f"{len(bad)} of {len(by)} probes REGRESSED: {bad}" if bad
      else f"{len(by)} probe(s) within {thr}x of the base")
PY
}

# show <judge output> prints the table and verdict, coloured on a terminal: a REGRESSED
# row in the error colour, a faster one in the pass colour, the verdict bold.
show() {
  local line
  if (( ! color )); then printf '%s\n' "$1"; return; fi
  while IFS= read -r line; do
    case "$line" in
      probe*)                  printf '   %s%s%s\n' "$U_MUTED" "$line" "$U_OFF" ;;
      *"probes REGRESSED"*)    printf '%s✗ %s%s\n' "$U_BOLD$U_ERR" "$line" "$U_OFF" ;;
      *"within"*"of the base") printf '%s✓ %s%s\n' "$U_BOLD$U_OK" "$line" "$U_OFF" ;;
      *REGRESSED)              printf '   %s%s%s\n' "$U_ERR" "$line" "$U_OFF" ;;
      *faster)                 printf '   %s%s%s\n' "$U_OK" "$line" "$U_OFF" ;;
      "")                      printf '\n' ;;
      *)                       printf '   %s\n' "$(ui_nums "$line")" ;;
    esac
  done <<<"$1"
}

if [[ "${1:-}" == --judge ]]; then
  shift; THRESHOLD=1.25
  if [[ "${1:-}" == --threshold ]]; then
    [[ $# -ge 2 ]] || usage; THRESHOLD="$2"; shift 2
  fi
  [[ $# -ge 1 ]] || usage
  for f in "$@"; do [[ -s "$f" ]] || { echo "perf-ab --judge: no rows in $f" >&2; exit 2; }; done
  out=$(judge "$THRESHOLD" "$@") || exit 2
  show "$out"
  [[ "$out" != *REGRESSED* ]] || exit 1
  exit 0
fi

[[ $# -ge 1 && "$1" != --* ]] || usage
BASE_REV="$1"; shift
REPS=5; FIRST=1; THRESHOLD=1.25; ONLY=(); OWED=0
while [[ $# -gt 0 ]]; do
  case "$1" in
    --reps)      [[ $# -ge 2 ]] || usage; REPS="$2"; shift 2 ;;
    --first-rep) [[ $# -ge 2 && "$2" =~ ^[1-9][0-9]*$ ]] || usage; FIRST="$2"; shift 2 ;;
    --threshold) [[ $# -ge 2 ]] || usage; THRESHOLD="$2"; shift 2 ;;
    --only)      [[ $# -ge 2 ]] || usage; ONLY=(--only "$2"); shift 2 ;;
    --owed)      OWED=1; shift ;;
    *)           usage ;;
  esac
done
BASE=$(git rev-parse --short "$BASE_REV^{commit}" 2>/dev/null) \
  || { echo "perf-ab: no such revision: $BASE_REV" >&2; exit 2; }
if (( OWED )); then
  [[ ${#ONLY[@]} -eq 0 ]] || usage
  sel=$(python3 scripts/perf-owed.py --base "$BASE" --kind probes) || exit 2
  case "$sel" in
    "")  echo "perf-ab --owed: the change since $BASE owes no probe"; exit 0 ;;
    all) ;;
    *)   ONLY=(--only "$sel") ;;
  esac
fi

require_primary "lein perf-ab"
perf_lock_take lein perf-ab "$@"

AB_ROOT="logs/perf-ab"
LOG="$AB_ROOT/run-$$.log"
TSV="$AB_ROOT/run-$$.tsv"
BASE_TREE="testbench/perf-ab/$BASE"
mkdir -p "$AB_ROOT" || exit 1

if [[ ! -f "$BASE_TREE/project.clj" ]]; then
  mkdir -p "$BASE_TREE" && git archive "$BASE" | tar -x -C "$BASE_TREE" || exit 1
fi
mkdir -p "$BASE_TREE/bench/vaelii/bench"
cp bench/vaelii/bench/ab.clj "$BASE_TREE/bench/vaelii/bench/ab.clj" || exit 1

runlog_start
{ revision_header "perf-ab against $BASE"
  echo "# base $(git log -1 --format='%h %s' "$BASE")"
  echo "# $REPS rep(s), threshold ${THRESHOLD}x"; } >"$LOG"
if (( LIVE )); then
  printf '%s\n' "$(ui_rule "$COLS" perf-ab "$REPS rep(s) · ${THRESHOLD}x · $(revision_brief)")"
  printf '   %sbase %s%s\n' "$U_MUTED" "$(git log -1 --format='%h %s' "$BASE")" "$U_OFF"
  printf '   %slog %s%s\n' "$U_MUTED" "$LOG" "$U_OFF"
  # The trap replaces perf_lock_take's, so it releases the perf lock itself.
  trap '[[ -z "${frame_pid:-}" ]] || kill "$frame_pid" 2>/dev/null; printf "\033[?25h"; rm -f "${SIDE_OUT:-}"; perf_lock_release' EXIT
else
  cat "$LOG"
  trap 'rm -f "${SIDE_OUT:-}"; perf_lock_release' EXIT
fi

# The probes in the order `vaelii.bench.ab` runs them, for the live row alone: the head's
# ab.clj runs on both sides, and a list read wrong misnames the row's probe and nothing else.
PROBES=()
while IFS= read -r p; do
  [[ ${#ONLY[@]} -eq 0 || ",${ONLY[1]}," == *",$p,"* ]] && PROBES+=("$p")
done < <(sed -n "/^(def probes/,/])/p" bench/vaelii/bench/ab.clj | grep -o "#'[A-Za-z0-9-]*" | cut -c3-)
SIDE_OUT="$AB_ROOT/run-$$.side"
RUN_T0=$SECONDS; SIDES_DONE=0

# ab_frame <name> <rep index> <side t0> paints the live row: a bar over every probe of
# every rep, the rep, side and probe running, and the run's clock.  The time left is read
# at the mean pace of the sides finished.
# shellcheck disable=SC2329  # runs through ui_follow's "$@"
ab_frame() {
  local name="$1" r="$2" t0="$3" got per=${#PROBES[@]} total reached text left
  got=$(grep -c '^ab-result' "$SIDE_OUT" 2>/dev/null); got=${got:-0}
  (( per > 0 )) || per=1
  total=$(( REPS * 2 * per )); reached=$(( SIDES_DONE * per + got ))
  text="rep $r/$REPS · $name"
  if ! grep -q '^ab-java' "$SIDE_OUT" 2>/dev/null; then text+=" · starting the JVM"
  elif (( got < ${#PROBES[@]} )); then text+=" · $((got + 1))/${#PROBES[@]} ${PROBES[got]}"; fi
  text+=" · $(ui_dur $((SECONDS - RUN_T0)))"
  if (( SIDES_DONE > 0 )); then
    left=$(( (t0 - RUN_T0) * (REPS * 2 - SIDES_DONE) / SIDES_DONE - (SECONDS - t0) ))
    (( left > 0 )) && text+=" · ~$(ui_dur "$left") left"
  fi
  ui_paint "  $U_ACC${UI_SPIN[SECONDS % 10]}$U_OFF $(ui_bar "$reached" "$total" 24) $(ui_nums "$text")"
}

# side <name> <dir>: one JVM, every probe, rows appended to the TSV.  A JVM that exits
# non-zero stopped at a probe that threw, and the probes after it printed nothing.
side() {
  local name="$1" dir="$2" out rc
  if (( LIVE )); then ui_follow ab_frame "$name" "$((rep - FIRST + 1))" "$SECONDS" & frame_pid=$!; fi
  (cd "$dir" && exec lein with-profile +bench run -m vaelii.bench.ab ${ONLY[@]+"${ONLY[@]}"}) >"$SIDE_OUT" 2>&1
  rc=$?
  if (( LIVE )); then kill "$frame_pid" 2>/dev/null; wait "$frame_pid" 2>/dev/null; frame_pid=""; fi
  out=$(<"$SIDE_OUT")
  SIDES_DONE=$((SIDES_DONE + 1))
  printf '%s\n' "$out" | sed "s/^/[$name] /" >>"$LOG"
  printf '%s\n' "$out" | awk -v s="$name" -v r="$rep" '$1=="ab-result"{print r"\t"s"\t"$2"\t"$3}' >>"$TSV"
  if [[ $rc -ne 0 ]] || ! grep -q '^ab-result' <<<"$out"; then
    echo "perf-ab: the $name JVM exited $rc after $(grep -c '^ab-result' <<<"$out") result(s):" >&2
    tail -20 <<<"$out" >&2
    return 1
  fi
}

: >"$TSV"
for rep in $(seq "$FIRST" $((FIRST + REPS - 1))); do
  (( LIVE )) || echo "perf-progress $((rep - FIRST + 1))/$REPS" >&2
  rep_t0=$SECONDS
  if (( rep % 2 )); then side base "$BASE_TREE" && side head "$ROOT"
  else                   side head "$ROOT"      && side base "$BASE_TREE"; fi || exit 3
  (( LIVE )) && printf '  %s %s\n' "${U_OK}✓${U_OFF}" \
    "$(ui_nums "rep $((rep - FIRST + 1))/$REPS · $(ui_dur $((SECONDS - rep_t0)))")"
done

out=$(judge "$THRESHOLD" "$TSV")
printf '%s\n' "$out" >>"$LOG"
show "$out"

ln -sfn "$(basename "$LOG")" "$AB_ROOT/latest" 2>/dev/null || true
verdict=$(grep -E '^[0-9]+ (probe\(s\) within|of [0-9]+ probes REGRESSED)' "$LOG" | tail -1)
[[ -n "$verdict" ]] || exit 1
if [[ "$verdict" == *REGRESSED* ]]; then rc=1; state=failed; else rc=0; state=passed; fi
runlog_record perf-ab "$BASE" "$state" "$verdict" "$LOG"
exit "$rc"
}
