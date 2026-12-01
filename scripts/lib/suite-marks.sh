#!/usr/bin/env bash
# scripts/lib/suite-marks.sh — the per-namespace progress of a `lein test` run, shared
# by the scripts that run the suite once per configuration and by test-selector.sh.
#
# `test-backends.sh` varies STORAGE, `test-sweeps.sh` the ENGINE implementation and
# `test-shuffle.sh` both, in a random order, and `test-selector.sh` runs one selector
# `lein gate` skips.  Each run boots a JVM, loads every test namespace, and then runs
# for up to twenty minutes; this file prints its progress as it goes.
#
# What is NOT here: each script's run loop, its interrupt handling and its
# summary.  Those touch variables only the caller has — a disk directory to
# clean, an env list to build — and generalizing them would buy indirection
# rather than reuse.  The rule for what belongs in this file is that it reads
# only its arguments.
#
# Sourced, never executed:
#   . scripts/lib/suite-marks.sh
#
# Every name below is read by the sourcing script and by nothing in here, which is
# what a library is and what SC2034 cannot see across a `.` boundary — hence the
# file-level disable rather than one per assignment.
# shellcheck disable=SC2034

# The revision helpers, which `gate.sh` takes without taking any of this.
# shellcheck source=scripts/lib/revision.sh
. "$(dirname "${BASH_SOURCE[0]}")/revision.sh"
# The `lein test :only` patterns `failing_namespaces` and `failing_tests` read, which the
# CI suite step reads too, as the run goes.
# shellcheck source=scripts/lib/failed-selectors.sh
. "$(dirname "${BASH_SOURCE[0]}")/failed-selectors.sh"

# Whether the run's OUTPUT reaches a terminal — the one switch behind both the
# colour below and the marks-vs-lines default further down.  `-t 1` answers it when
# this script's own stdout IS that terminal, which it is for a direct
# `./scripts/test-shuffle.sh`.  A caller wedged behind a pipe it cannot see past —
# `lein test-shuffle` reaches the script through lein-shell, which always pipes the
# child's stdout — cannot ask `-t 1`, so it sets SUITE_TTY to the answer only it
# holds (the alias reads the leiningen JVM's own `System/console`).  Unset, the
# common case, is just `-t 1` as before.
if [[ -n "${SUITE_TTY:-}" ]]; then
  if [[ "$SUITE_TTY" == 0 ]]; then IS_TTY=0; else IS_TTY=1; fi
elif [[ -t 1 ]]; then IS_TTY=1; else IS_TTY=0; fi

# Colour only when someone is watching; a redirected run stays greppable.  The colours
# are scripts/lib/ui.sh's palette roles, so VAELII_COLOR, VAELII_THEME and VAELII_PALETTE
# apply here as they do to `lein lint`, `lein gate` and `lein perf`.
# shellcheck source=scripts/lib/ui.sh
. "$(dirname "${BASH_SOURCE[0]}")/ui.sh"
if ui_color_wanted "$IS_TTY"; then ui_init 1; else ui_init 0; fi
GREEN="$U_OK"; RED="$U_ERR"; DIM="$U_MUTED"; BOLD="$U_BOLD"; OFF="$U_OFF"
TICK="${GREEN}✔${OFF}"
CROSS="${RED}✘${OFF}"

# MARKS or LINES: the same progress, rendered for whoever is reading it.
#
# A terminal gets `marks`: one row per run, repainted in place (`ns_live`).  Everything
# else — a redirect, a pipe, a `nohup … | tail -f`, CI, a scripted shell, a `TERM=dumb`
# terminal, which has no cursor motion — gets one line
# per namespace, because cursor motion in a file is noise and a line per namespace names
# which one was slow or running when the run died.  `SUITE_PROGRESS=marks|lines` forces
# either.
case "$(printf '%s' "${SUITE_PROGRESS:-auto}" | tr '[:upper:]' '[:lower:]')" in
  marks)   PROGRESS=marks ;;
  lines)   PROGRESS=lines ;;
  auto|"") if (( IS_TTY )) && [[ "${TERM:-}" != dumb ]]; then PROGRESS=marks; else PROGRESS=lines; fi ;;
  *) echo "SUITE_PROGRESS must be marks, lines or auto (got $SUITE_PROGRESS)" >&2; exit 2 ;;
esac

# What a run pipes its output into.  The caller sets `RUN_START=$SECONDS` first, so
# a line can carry the run's own clock rather than the script's.
ns_progress() {
  if [[ "$PROGRESS" == marks ]]; then ns_live; else ns_lines; fi
}

# what `lein test` compiles before it can run the first namespace — the number the
# wait is proportional to, and NOT the number of marks a run will print: the
# selector narrows what RUNS, never what is loaded, so every run pays this in full.
NS_COUNT=$(find test -name '*_test.clj' | wc -l | tr -d ' ')

# …and how many of them the selector will actually run, which is the denominator the
# marks count towards.  Leiningen prints one `lein test <ns>` header per namespace
# holding at least one SELECTED test, so a namespace whose every test is `^:slow`
# emits nothing under `:default` and would otherwise leave the count short.  Read off
# the source: the three forms that define a test all sit at column 0, and a `^:slow`
# on the `ns` form marks the whole file (which is what leiningen's metadata merge
# means).
TEST_FORM='^\((tu/deftest-kb|deftest|defspec) '
selected_ns_count() {
  local sel="$1" f slow plain count=0
  while IFS= read -r f; do
    if grep -qE '^\(ns +\^:slow' "$f"; then
      slow=1; plain=0
    else
      slow=$(grep -cE "$TEST_FORM\\^:slow" "$f")
      plain=$(grep -cE "${TEST_FORM}[^^]" "$f")
    fi
    case "$sel" in
      :slow)    (( slow  > 0 )) && count=$((count + 1)) ;;
      :default) (( plain > 0 )) && count=$((count + 1)) ;;
      :all)     count=$((count + 1)) ;;
      # any other mark selector (`:red`, `:fuzz`, `:multi-jvm`): a test form or the ns form
      # carries the mark
      *) grep -qE "^\(ns +\^${sel}|${TEST_FORM}\^${sel}" "$f" && count=$((count + 1)) ;;
    esac
  done < <(find test -name '*_test.clj')
  echo "$count"
}

# The terminal's size: the width bounds the live row and the title rules.
#
# THE SIZE IS ASKED OF `/dev/tty` FIRST, and that is not belt-and-braces.  `tput` reads
# the size from its own stdout, and every script sourcing this file can be reached
# through a pipe — `lein test-backends` and `lein test-matrix` go through lein-shell,
# which always pipes the child's stdout — where `tput` answers terminfo's DEFAULTS, 80
# by 24, rather than the terminal's size.  `/dev/tty` is the controlling terminal
# whatever stdout has been redirected to, so `stty` on it answers where `tput` cannot.
# Where there is no controlling terminal either — CI, a cron, a container — both fail
# and the defaults are the answer.  `SUITE_TTY` already carries the tty question
# across the same boundary for the same reason; this carries the size.
term_size() {                                      # -> "<rows> <cols>"
  local s
  # the `2>/dev/null` is on the GROUP, not on `stty`: where there is no controlling
  # terminal the `</dev/tty` fails during redirection, before `stty` runs, and bash
  # reports that on its own stderr — a diagnostic on every CI run for a probe that is
  # allowed to fail.
  { s=$(stty size </dev/tty); } 2>/dev/null
  [[ "$s" =~ ^[0-9]+\ [0-9]+$ ]] && { printf '%s' "$s"; return; }
  printf '%s %s' "$(tput lines 2>/dev/null)" "$(tput cols 2>/dev/null)"
}
read -r ROWS COLS <<<"$(term_size)"
[[ "$COLS" =~ ^[0-9]+$ ]] && (( COLS >= 40 )) || COLS=80   # a pty can report 0
# The height matters to one caller — `test-matrix.sh` will not paint a frame taller than
# the terminal, because a frame that scrolls cannot be repainted in place.
[[ "$ROWS" =~ ^[0-9]+$ ]] && (( ROWS >= 10 )) || ROWS=24
RULE_COLS=$COLS; (( RULE_COLS > 110 )) && RULE_COLS=110

# One row per run on a terminal, repainted in place: a bar of the namespaces reached
# against `$RUN_NS_COUNT`, the run's clock, the namespace running and the namespaces
# failing so far.  Until the first namespace starts, the row counts the JVM's load of all
# `$NS_COUNT` test namespaces.  `read -t 1` ticks the clock between lines; the row
# repaints once a second, and when the namespace or the failing count changes.  The row
# is erased at the end, where the caller prints the run's summary row.
#
# Bash 3.2's `read -t` returns 1 on a timeout and at EOF alike.  A read at EOF returns at
# once, and a timeout waits a full second, which always moves `$SECONDS`: a failed read
# within one second is EOF.
#
# `lein test` prints `lein test <ns>` before running that namespace and `lein test
# :only <ns>/<test>` above every failure inside one, and a failure line names its own
# namespace.  Both callers' `$RUN_NS_COUNT` and `$NS_COUNT` are set before the run.
ns_live() {
  local line rest nsb ns="" reached=0 bad=" " nbad=0 t0="${RUN_START:-$SECONDS}" last=-1
  local text col bw=24 room s0
  trap 'printf "\r\033[K\033[?25h"; exit 130' INT TERM
  printf '\033[?25l'
  while :; do
    s0=$SECONDS
    if IFS= read -r -t 1 line; then
      case "$line" in
        "lein test :only "*)
          rest="${line#lein test :only }"; nsb="${rest%%/*}"
          [[ "$bad" == *" $nsb "* ]] || { bad+="$nsb "; nbad=$((nbad + 1)); last=-1; } ;;
        "lein test "*)
          rest="${line#lein test }"
          [[ "$rest" =~ ^[A-Za-z0-9._-]+$ ]] && { ns="${rest#vaelii.}"; reached=$((reached + 1)); last=-1; } ;;
      esac
    else
      (( SECONDS != s0 )) || break
    fi
    (( SECONDS == last )) && continue
    last=$SECONDS
    col="$U_ACC"; (( nbad > 0 )) && col="$U_ERR"
    if (( reached == 0 )); then
      text="loading $NS_COUNT test namespaces · $(ui_dur $((SECONDS - t0)))"
    else
      text="$reached/$RUN_NS_COUNT · $(ui_dur $((SECONDS - t0)))"
      (( nbad > 0 )) && text+=" · $nbad failing"
      room=$(( COLS - bw - 10 - ${#text} ))
      (( room >= 8 )) && text+=" · $(ui_clip "$ns" "$room")"
    fi
    printf '\r\033[K  %s%s%s %s  %s' "$U_ACC" "${UI_SPIN[SECONDS % 10]}" "$U_OFF" \
      "$(ui_bar "$reached" "${RUN_NS_COUNT:-1}" "$bw" "$col")" "$(ui_nums "$text")"
  done
  printf '\r\033[K\033[?25h'
}

# The same progress, one line per namespace — what a log, a pipe or CI gets.
#
# Named, counted and timed twice: the namespace's own seconds and the run's, so a
# tail of a 20-minute log answers "where is it, how far in, and what is slow" from
# the last line rather than from a row of identical ticks.  The name is what makes
# it worth the lines: a ✘ says which file to open the moment it happens, and a run
# killed mid-namespace leaves the namespace it was in as the last thing it said.
#
# Bash rather than awk, for the clock: the awk macOS ships has no `systime`, and a
# `date` per namespace is a fork per namespace to learn what `$SECONDS` already
# knows.  The reading rules are `ns_live`'s above, including the one about a
# failure report being attributed to the namespace it names.
ns_lines() {
  local line rest only ns="" bad_ns="" mark count=0 ns_t0=0 now
  local t0="${RUN_START:-$SECONDS}" digits=${#RUN_NS_COUNT}

  # Reached through dynamic scope, so it reads and clears the locals above; a
  # namespace is emitted when the next one starts, which is when its verdict and
  # its duration are both known.
  _ns_line() {
    [[ -z "$ns" ]] && return 0
    now=$SECONDS
    count=$((count + 1))
    if [[ "$bad_ns" == "$ns" ]]; then mark="$CROSS"; else mark="$TICK"; fi
    printf '  %s %*d/%d  %-44s %7s %8s\n' \
      "$mark" "$digits" "$count" "$RUN_NS_COUNT" "$ns" \
      "$(ui_dur $((now - ns_t0)))" "$(ui_dur $((now - t0)))"
    ns=""
  }

  while IFS= read -r line; do
    case "$line" in
      "lein test :only "*)                         # a failure, inside the namespace it names
        only="${line#lein test :only }"; bad_ns="${only%%/*}" ;;
      "lein test "*)
        rest="${line#lein test }"
        [[ "$rest" =~ ^[A-Za-z0-9._-]+$ ]] || continue
        _ns_line; ns="$rest"; ns_t0=$SECONDS ;;
      "Ran "*" tests containing "*) _ns_line ;;
    esac
  done
  _ns_line                                         # a run that died before `Ran`
}

# The two lines clojure.test prints last, tightened into one column, plus the
# failing namespaces a red run should name under its summary.  Both read the log
# rather than the exit code, so a run that died before printing them says "did
# not finish" instead of claiming a count it never reached.
run_summary() {
  grep -aE '^Ran [0-9]+ tests' "$1" | tail -1 \
    | sed -E 's/^Ran ([0-9]+) tests containing ([0-9]+) assertions\.?$/\1 tests, \2 assertions/'
}
run_counts() {
  grep -aE '^[0-9]+ failures, [0-9]+ errors' "$1" | tail -1 | sed 's/\.$//'
}
failing_namespaces() {
  grep -aoE "^lein test :only ${FAILED_SELECTOR_NS}/" "$1" \
    | sed -E 's|^lein test :only ||; s|/$||' | sort -u
}

# The same failures one level finer, `<namespace>/<test>` each — and the level the
# question a red matrix asks second is answered at.  "Which namespace" cannot tell a
# broken test from a backend that disagrees; "which test, under which configurations"
# can: the same test failing under every run is the suite's answer at this revision,
# and a test failing under only some of them is a difference between them, which is the
# whole reason there is more than one run.
failing_tests() {
  grep -aoE "^lein test :only ${FAILED_SELECTOR_NS}/${FAILED_SELECTOR_TEST}" "$1" \
    | sed -E 's|^lein test :only ||' | sort -u
}

# The assertion count alone, for `assertion_deltas_ok` — empty for a run that never
# printed one, which that function skips rather than counting as a zero.
run_assertions() {
  run_summary "$1" | sed -nE 's/^[0-9]+ tests, ([0-9]+) assertions$/\1/p'
}

# ---- the runners' report lines ------------------------------------------------
# `test-backends.sh`, `test-sweeps.sh` and `test-shuffle.sh` print through these, in the
# palette and layout of `lein test-matrix`.

# suite_title <title> <right> prints the title rule a runner opens with.
suite_title() { printf '%s\n' "$(ui_rule "$RULE_COLS" "$1" "$2")"; }

# suite_note <text> prints an indented muted line: the logs directory, the command
# that reproduces a run.
suite_note() { printf '   %s%s%s\n' "$U_MUTED" "$1" "$U_OFF"; }

# suite_warn <text> prints an indented warning line.
suite_warn() { printf '   %s⚠ %s%s\n' "$U_WARN" "$1" "$U_OFF"; }

# suite_row <ok?> <name> <log> <seconds> <rev> prints one run's row: its mark, its name,
# the counts clojure.test closed the log with (or `did not finish`), its time and the
# revision it ran at.  A red run's failing namespaces follow, one per line.
suite_row() {
  local mark="$TICK" base="$U_MUTED" summary counts
  [[ "$1" == 1 ]] || { mark="$CROSS"; base="$U_ERR"; }
  summary=$(run_summary "$3"); counts=$(run_counts "$3")
  printf '  %s %s%-16s%s %s  %s\n' "$mark" "$U_INK" "$2" "$U_OFF" \
    "$(ui_nums "$(ui_pad "${summary:-did not finish}${counts:+ · $counts}" 54)" "$base")" \
    "$(ui_nums "$(ui_dur "$4") · $5")"
  [[ "$1" == 1 ]] && return 0
  while read -r ns; do
    [[ -n "$ns" ]] && printf '      %s %s\n' "$CROSS" "$ns"
  done < <(failing_namespaces "$3")
}

# suite_verdict <ok?> <text> [<muted tail>] prints the closing rule and the verdict line.
suite_verdict() {
  local col="$U_OK" mark="✓"
  [[ "$1" == 1 ]] || { col="$U_ERR"; mark="✗"; }
  printf '%s\n' "$(ui_rule "$RULE_COLS" "" "$(revision_brief)")"
  printf '%s%s %s%s' "$U_BOLD$col" "$mark" "$2" "$U_OFF"
  [[ -n "${3:-}" ]] && printf '  %s%s%s' "$U_MUTED" "$3" "$U_OFF"
  printf '\n'
}

