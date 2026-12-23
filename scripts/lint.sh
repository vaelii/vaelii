#!/usr/bin/env bash
# scripts/lint.sh — unified static-analysis runner behind `lein lint`.
#
# Runs every check (NOT fail-fast, so one pass surfaces every problem), captures
# each one's output + exit code, and prints a uniform report under a title rule
# (scripts/lib/ui.sh): one ✓/✗ line per check, the seconds of each one taking 2 or
# more, `<scope> · <verdict>` on success (`summary`), and the full captured detail only
# under a FAILED check.  On a terminal a running check's row counts its seconds in place.
# Exit non-zero iff any check failed.
#
# The checks run in three concurrent LANES; see the LANES block below for the
# split and why it is lanes rather than one job per check.  Rows print in the order
# the checks started (`report`).  LINT_SERIAL=1
# runs the lanes one after another, for a machine with no headroom for two JVMs.
#
#   - glossary    structural lint for docs/glossary.md (badges + order + links)
#   - versions    the coordinates this tree states twice agree (defproject's version,
#                 lein-cloverage, slf4j-nop)
#   - links       relative markdown links across README + docs/ resolve
#   - drift       doc claims about the code still match the code
#   - conflicts   no tracked file carries a git conflict marker
#   - kondo       clj-kondo over src + test + bench   (native binary; a NOTE
#                 under the row when the local version is not CI's)
#   - cljfmt      `lein cljfmt check` — formatting     (config in project.clj :cljfmt)
#   - shellcheck  the repo's shell scripts
#   - reflect     a compile pass over src + bench; any reflection/boxing warning
#                 fails.  The test tree is covered by gate.sh instead — see the
#                 header of scripts/check-reflection.sh for why the split exists
#   - unused      a public var under impl/ that nothing references, against
#                 scripts/unused-publics-baseline.txt
#   - prose       metaphor and aphorism where a mechanism has a name, and the words
#                 that name several mechanisms, against the per-file budget in
#                 scripts/prose-baseline.txt (CONTRIBUTING §3.10).  P7, a prose
#                 sentence of 40 or more words, has its own per-file budget in
#                 scripts/prose-length-baseline.txt.  The check's own tests,
#                 scripts/test_check_prose.py, run first
#   - derived     every stateful def under impl/ and every Reasoning field has a
#                 derived-state register row, or a reason in its allowlist
#   - doc-size    docstring lines past the 8th and comment lines per file, against
#                 the per-file budget in scripts/doc-size-baseline.txt
#   - perf-owed   scripts/test_perf_owed.py, the tests of the selector behind
#                 `lein perf --owed` and `lein gate`'s perf owed lines
#   - fork-trust  scripts/test_ci_fork_trust.py, the tests of the script behind
#                 history-pr.yml's `trust` job, against the authorship checker that
#                 CI_FORK_TRUST_CHECKER names.  Skipped locally without it; fails on CI
#
#   lein lint               # the clean report
#   VERBOSE=1 lein lint     # also dump each check's full output, pass or fail
#   bash scripts/lint.sh -v # same, when run directly
#
# EVERY RUN KEEPS ITS REPORT.  The report goes to `logs/lint/run-<pid>.log` as
# well as to the console, `logs/lint/latest` points at the newest, and one row
# lands in `logs/runs.tsv` naming the revision, the clock and the verdict
# (scripts/lib/runlog.sh).  Under `lein gate` this is the second copy — `lein gate`
# captures its own stage log — and it is kept because the two answer different
# questions: `lein gate`'s copy is one run's output under `target/`, which `lein
# clean` deletes, and this is the history of what this checkout has linted.
#
# The granular `lein lint-glossary` / `lint-versions` / `lint-links` /
# `lint-drift` / `lint-kondo` / `lint-cljfmt` / `lint-shellcheck` /
# `lint-reflect` / `lint-unused` / `lint-prose` / `lint-derived` aliases run a
# single check for a quick one-off.
{ # one brace group, read whole before it runs: scripts/lint-shellcheck.sh says why
set -uo pipefail   # NOT -e: every check must run even after one fails.

ROOT="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
cd "$ROOT" || exit 1

# The Python checks read UTF-8 docs with a bare `open()`, whose encoding is the
# locale's: UTF-8 on macOS and Linux, cp1252 on Windows — where it raises on the
# docs' em-dashes, or under `errors="replace"` reads them garbled.  UTF-8 mode makes
# it UTF-8 everywhere (PEP 540), and the `lint-*` aliases in project.clj set it too.
export PYTHONUTF8=1

# shellcheck source=scripts/lib/runlog.sh
. "$ROOT/scripts/lib/runlog.sh"
# shellcheck source=scripts/lib/ui.sh
. "$ROOT/scripts/lib/ui.sh"

LINT_ROOT="logs/lint"
LOG="$LINT_ROOT/run-$$.log"
mkdir -p "$LINT_ROOT" || exit 1

# `--tty` / `--no-tty` come first from the `lein lint` alias, which reads leiningen's
# `System/console`: lein-shell pipes this script's stdout, so `-t 1` cannot say whether
# a terminal is watching.  Run directly, `-t 1` answers.
IS_TTY=0; [[ -t 1 ]] && IS_TTY=1
case "${1:-}" in
  --tty)    IS_TTY=1; shift ;;
  --no-tty) IS_TTY=0; shift ;;
esac

# Read the inherited VERBOSE env (or a -v arg) before normalizing it to 0/1 —
# don't reset to 0 first, that would clobber `VERBOSE=1 lein lint`.
if [[ "${1:-}" == "-v" || "${VERBOSE:-0}" == "1" ]]; then VERBOSE=1; else VERBOSE=0; fi

# Colour follows `ui_color_wanted` (scripts/lib/ui.sh).  LIVE repaints the row a check
# is waiting on, so it wants a terminal and not merely colour.
color=0; ui_color_wanted "$IS_TTY" && color=1
ui_init "$color"
LIVE=0; (( IS_TTY && color )) && LIVE=1
COLS=$(ui_cols); (( COLS > 100 )) && COLS=100

pass=0; fail=0; failed_labels=()
# The `.XXXXXX` is mandatory, not decoration.  `-t` means two different things:
# BSD mktemp (macOS) takes a PREFIX and appends its own randomness, while GNU
# coreutils takes a TEMPLATE and rejects one with fewer than three X's.  So a
# bare `-t vaelii-lint` works here and dies on every Linux runner with "too few
# X's in template" — leaving `$DIR` empty, every check writing to nothing, and
# all of them reported as FAILED.  A template with X's satisfies both.  Same
# spelling as vaelii-foreign's scripts/lint.sh.
DIR="$(mktemp -d -t vaelii-lint.XXXXXX)"
trap 'rm -f "$DIR"/* 2>/dev/null; rmdir "$DIR" 2>/dev/null' EXIT

# summary <label> <outfile> prints a passing check's row as `<scope>\t<verdict>\t<note>`,
# read off the tool's own output: what the check read, counted, then what it found.  The
# verdict is `clean` (no finding), `pass` (a test suite), `at budget` (every finding within
# its ratchet's baseline).  A finding fails its row, so no passing row counts one.  The note is a
# third figure, or empty.  kondo and cljfmt print no count, so their scope is the files
# under the paths each is given, by the extensions each reads.
summary() {
  local label="$1" o="$2" scope="" verdict="clean" note="" t
  case "$label" in
    glossary)   scope="$(grep -oE '[0-9]+ entries' "$o" | head -1)" ;;
    versions)   t="$(sed -n 's/^lint-versions: OK (\(.*\))$/\1/p' "$o" | head -1)"
                scope="$(grep -oE '[a-z][a-z0-9-]* [0-9][0-9A-Za-z.-]*' <<<"$t" | wc -l | tr -d ' ') versions"
                note="$(grep -oE '^vaelii [^ ]+' <<<"$t")" ;;
    links)      scope="$(grep -oE 'All [0-9]+ local markdown links and [0-9]+' "$o" \
                         | awk '{ print $2 + $7 " links" }')" ;;
    drift)      scope="$(grep -oE 'across [0-9]+ docs' "$o" | tail -1 | sed 's/^across //')" ;;
    conflicts)  scope="$(grep -oE '[0-9]+ tracked files' "$o" | sed 's/ tracked//')" ;;
    kondo)      scope="$(find src test bench -type f \( -name '*.clj' -o -name '*.cljc' -o -name '*.cljs' \
                         -o -name '*.edn' \) | wc -l | tr -d ' ') files" ;;
    cljfmt)     scope="$(find src test -type f \( -name '*.clj' -o -name '*.cljc' -o -name '*.cljs' \
                         -o -name '*.cljx' -o -name '*.bb' \) | wc -l | tr -d ' ') files" ;;
    shellcheck) scope="$(grep -oE '[0-9]+ scripts' "$o" | head -1)" ;;
    reflect)    scope="$(grep -oE '[0-9]+ namespaces' "$o" | head -1)" ;;
    unused)     scope="$(grep -oE '[0-9]+ public vars' "$o" | head -1)"; verdict="at budget"
                note="$(grep -oE '^[0-9]+ known' "$o" | head -1)" ;;
    prose)      scope="$(grep -oE '[0-9]+ files read' "$o" | sed 's/ read//')"; verdict="at budget"
                note="$(grep -oE '[0-9]+ of [0-9]+ allowed' "$o" | awk '{ s += $1 } END { if (NR) print s " allowed" }')" ;;
    derived)    scope="$(grep -oE '[0-9]+ stateful defs' "$o" | head -1)" ;;
    doc-size)   t="$(grep -oE '[0-9]+ excess docstring lines, [0-9]+ comment lines in [0-9]+ files' "$o" | head -1)"
                scope="$(grep -oE '[0-9]+ files' <<<"$t")"; verdict="at budget"
                note="$(awk '{ print $1 " docstring + " $5 " comment lines" }' <<<"$t")" ;;
    perf-owed)  scope="$(grep -oE '^Ran [0-9]+ tests' "$o" | sed 's/^Ran //')"; verdict="pass" ;;
    fork-trust) scope="$(grep -oE '^Ran [0-9]+ tests' "$o" | sed 's/^Ran //')"; verdict="pass"
                if grep -q '^fork-trust: skipped' "$o"; then scope="no checker"; verdict="skipped"; fi ;;
  esac
  printf '%s\t%s\t%s\n' "$scope" "$verdict" "$note"
}

# row_text <label> <outfile> renders `summary`'s three fields: the scope in a column, its
# numbers bright, then the verdict in its colour and the note.
row_text() {
  local scope verdict note col="$U_OK"
  IFS=$'\t' read -r scope verdict note < <(summary "$1" "$2")
  [[ "$verdict" == "at budget" || "$verdict" == "skipped" ]] && col="$U_INK"
  printf '%s %s·%s %s%s%s' "$(ui_nums "$(ui_pad "$scope" 18)")" "$U_MUTED" "$U_OFF" "$col" "$verdict" "$U_OFF"
  [[ -n "$note" ]] && printf ' %s·%s %s' "$U_MUTED" "$U_OFF" "$(ui_nums "$note")"
  return 0
}

# emit <line> — one report line, to the console and to the run's log.  The console alone
# gets what `report` repaints while a check runs, so the log holds whole rows only:
# vaelii-top and `lein gate` read a row as two spaces, the label, then ✓ or ✗.
emit() { printf '%s\n' "$1"; printf '%s\n' "$1" >>"$LOG"; }

# row_head <label> — the row up to its mark: the two-space indent and the label column.
row_head() { printf '  %s%-11s%s ' "$U_INK" "$1" "$U_OFF"; }

# row_tail <label> <rc> <outfile> <seconds> prints a finished row after its head: the mark,
# the check's seconds in a right-aligned column (blank under 2), and its summary.
row_tail() {
  local tstr="    "
  (( $4 >= 2 )) && tstr=$(printf '%s%4s%s' "$U_MUTED" "$(ui_dur "$4")" "$U_OFF")
  if [[ $2 -eq 0 ]]; then printf '%s✓%s %s  %s' "$U_OK" "$U_OFF" "$tstr" "$(row_text "$1" "$3")"
  else printf '%s✗%s %s  %sFAILED%s' "$U_ERR" "$U_OFF" "$tstr" "$U_BOLD$U_ERR" "$U_OFF"; fi
}

# finished_tail <label> prints `row_tail` for a check that has reported.  The text is
# rendered once into "$DIR/<label>.tail", because a live report repaints a finished row on
# every tick until the rows above it finish.
finished_tail() {
  local f="$DIR/$1.tail" rc t
  if [[ ! -s "$f" ]]; then
    read -r rc <"$DIR/$1.rc"; read -r t <"$DIR/$1.t"
    row_tail "$1" "$rc" "$DIR/$1.out" "$t" >"$f"
  fi
  cat "$f"
}

# print_status <label> prints a reported check's row for good, counts it, and prints the
# detail under it: a failure's captured output, or a pass's under VERBOSE.  Off a live
# terminal `report` has already printed the row head to the console.
print_status() {
  local label="$1" o="$DIR/$1.out" rc tail
  read -r rc <"$DIR/$label.rc"
  tail="$(finished_tail "$label")"
  if [[ $rc -eq 0 ]]; then pass=$((pass + 1)); else fail=$((fail + 1)); failed_labels+=("$label"); fi
  if (( LIVE )); then printf '\r\033[K%s%s\n' "$(row_head "$label")" "$tail"
  else printf '%s\n' "$tail"; fi
  printf '%s%s\n' "$(row_head "$label")" "$tail" >>"$LOG"
  if [[ $rc -eq 0 ]]; then
    [[ $VERBOSE -eq 1 ]] && while IFS= read -r line; do emit "        $line"; done <"$o"
    return 0
  fi
  # cljfmt's failure detail is the whole reformat diff, and `lein fix` is what
  # applies it — so the diff is noise in a report you read to decide what to do,
  # and on a big rewrite it buries every other check's finding.  Keep cljfmt's
  # own file list and count, drop the diff, unless VERBOSE asked for all of
  # it.  Every other check's detail IS the
  # finding, so it prints in full.
  if [[ "$label" == cljfmt && $VERBOSE -eq 0 ]]; then
    while IFS= read -r line; do emit "        $line"; done \
      < <(grep -E 'has incorrect formatting|[0-9]+ file\(s\) formatted incorrectly' "$o")
  else
    while IFS= read -r line; do emit "        $line"; done <"$o"
  fi
  [[ "$label" == cljfmt ]] && emit "        ${U_ACC}→ run \`lein fix\`${U_OFF}"
  return 0
}

# tool_hint <bin> — one-line install pointer for a lint dep beyond java/lein.
tool_hint() {
  case "$1" in
    clj-kondo)  echo "brew install borkdude/brew/clj-kondo (macOS), or https://github.com/clj-kondo/clj-kondo/blob/master/doc/install.md" ;;
    shellcheck) echo "brew install shellcheck (macOS), or your distro's shellcheck package" ;;
    python3)    echo "brew install python3 (macOS), or your distro's python3 package" ;;
    *)          echo "" ;;
  esac
}

# check <label> -- <cmd...> — run a check into "$DIR/<label>.{out,rc,t}".  <cmd...>
# starts with the binary it needs, so a missing one is detected here once.  This
# runs inside a lane, off the report's thread; `report` renders the result.
# `.s0` holds the clock the check started at, which a live row counts up from.
check() {
  local label="$1"; shift
  [[ "${1:-}" == "--" ]] && shift
  local bin="$1" hint start=$SECONDS rc
  printf '%s\n' "$start" >"$DIR/$label.s0"
  if ! command -v "$bin" >/dev/null 2>&1; then
    hint="$(tool_hint "$bin")"
    { printf '%s not found on PATH.\n' "$bin"
      [[ -n "$hint" ]] && printf 'Install: %s\n' "$hint"
    } >"$DIR/$label.out"
    printf '0\n' >"$DIR/$label.t"; printf '127\n' >"$DIR/$label.rc"
    return
  fi
  "$@" >"$DIR/$label.out" 2>&1
  rc=$?
  # The clock lands BEFORE the exit code: `report` waits on `.rc` and then
  # reads `.t`, so writing them the other way round races an empty duration.
  printf '%s\n' "$((SECONDS - start))" >"$DIR/$label.t"
  printf '%s\n' "$rc" >"$DIR/$label.rc"
}

# live_row <label> <tick> prints a started check's row for the live repaint: the finished
# row once the check has reported, else a spinner and the seconds it has run.
live_row() {
  local s0
  if [[ -s "$DIR/$1.rc" ]]; then printf '%s%s' "$(row_head "$1")" "$(finished_tail "$1")"; return; fi
  read -r s0 <"$DIR/$1.s0"
  printf '%s%s%s%s %s%4s  running%s' "$(row_head "$1")" "$U_ACC" "${UI_SPIN[$2 % 10]}" "$U_OFF" \
    "$U_MUTED" "$(ui_dur $((SECONDS - s0)))" "$U_OFF"
}

# report prints one row per check, in the order the checks started, and returns once every
# check has reported.  Checks first seen in the same poll take CHECKS' order.  A row commits
# when it and every row above it have reported: it prints for good, with its detail under
# it.  On a live terminal the rows below the last committed one repaint in place every
# 0.2s.  Off one, the next row's head prints as soon as its check starts.
report() {
  local order=() seen=" " c i next=0 headed=-1 k=0 alive pid
  while (( next < ${#CHECKS[@]} )); do
    alive=0
    for pid in "${LANE_PIDS[@]}"; do kill -0 "$pid" 2>/dev/null && alive=1; done
    for c in "${CHECKS[@]}"; do
      if (( ! alive )) && [[ ! -s "$DIR/$c.rc" ]]; then
        # Every lane is gone and this check never reported: one died (OOM-killed, or a
        # signal).  Say that rather than wait on a file nothing will write.
        printf 'lint: the lane running %s exited before it reported.\n' "$c" >"$DIR/$c.out"
        printf '0\n' >"$DIR/$c.t"; printf '127\n' >"$DIR/$c.rc"
      fi
      [[ "$seen" == *" $c "* ]] && continue
      [[ -s "$DIR/$c.s0" || -s "$DIR/$c.rc" ]] || continue
      order+=("$c"); seen+="$c "
    done
    if (( next < ${#order[@]} )) && [[ -s "$DIR/${order[next]}.rc" ]]; then
      (( LIVE )) && ui_frame_erase
      while (( next < ${#order[@]} )) && [[ -s "$DIR/${order[next]}.rc" ]]; do
        (( LIVE || headed == next )) || printf '%s' "$(row_head "${order[next]}")"
        print_status "${order[next]}"
        [[ "${order[next]}" == kondo ]] && kondo_version_note
        next=$((next + 1))
      done
    fi
    if (( LIVE )); then
      ui_frame_start
      for ((i = next; i < ${#order[@]}; i++)); do ui_paint "$(live_row "${order[i]}" "$k")"; done
      ui_frame_end
    elif (( next < ${#order[@]} && headed != next )); then
      printf '%s' "$(row_head "${order[next]}")"; headed=$next
    fi
    (( next < ${#CHECKS[@]} )) && sleep 0.2
    k=$((k + 1))
  done
}

# kondo_version_note — say so when the local clj-kondo is not the one CI uses.
#
# The kondo check runs whatever binary is on PATH, and CI runs the version
# `.github/workflows/lint.yml` names.  Nothing made those the same, so a local
# `lint: 6/6 clean` could sit against a red CI lint: a newer kondo infers more
# and flags what an older one passes, which is a green squash arriving on
# staging with five errors waiting for it.
#
# A NOTE and never a failure.  CI's version moves whenever the workflow
# is edited, and a package manager can lag it for weeks — brew runs as much as
# four months behind it, which opens a time window where no `brew install` can
# satisfy a hard check.  Refusing to run the linter at all during that time window
# costs more than the drift it would report.  Silent when the two agree,
# and silent when either side cannot be read: an unreadable CI version is a fact about
# this script's parsing, not a finding about the tree.
kondo_version_note() {
  local ci_ver have
  command -v clj-kondo >/dev/null 2>&1 || return 0
  ci_ver="$(sed -n 's/^[[:space:]]*clj-kondo:[[:space:]]*\([0-9][0-9.]*\).*/\1/p' \
           .github/workflows/lint.yml 2>/dev/null | head -1)"
  have="$(clj-kondo --version 2>/dev/null \
            | grep -oE '[0-9]{4}\.[0-9]{2}\.[0-9]{2}' | head -1)"
  [[ -n "$ci_ver" && -n "$have" && "$ci_ver" != "$have" ]] || return 0
  emit "$(printf '  %-11s %s! local %s, CI uses %s — CI can fail on what this passes%s' \
         '' "$U_WARN" "$have" "$ci_ver" "$U_OFF")"
  emit "$(printf '  %-11s %s  brew upgrade borkdude/brew/clj-kondo, or install-clj-kondo --version %s%s' \
         '' "$U_MUTED" "$ci_ver" "$U_OFF")"
}

# LANES.  The checks are split across three lanes that run at once, each lane
# sequential.  Not one job per check, for two reasons:
#
#   - `kondo` and `unused` both shell out to clj-kondo, which reads and writes
#     one shared `.clj-kondo/.cache`.  Two at once race it.  A lane keeps that
#     pair in order without a lock.
#   - the two JVMs (cljfmt, and the compile pass behind reflect) share a lane, so
#     lint holds one JVM at a time beside whatever suite the machine is running.
#
# The split is by cost, so the lanes finish together (seconds measured with the box at a
# load average of 25):
#
#   A  cljfmt, reflect, shellcheck                  ~53s
#   B  kondo, unused                                ~57s
#   C  the other ten                                ~55s
#
# Wall clock is the longest lane's, where a serial run's was the sum.  A lane that
# outgrows the other two is the signal to rebalance.
lane_a() {
  # LEIN_JVM_OPTS without the launcher's C1 cap: cljfmt runs in leiningen's own
  # JVM, which project.clj's :jvm-opts does not reach (the note there).
  check cljfmt     -- env LEIN_JVM_OPTS=-XX:+TieredCompilation lein cljfmt check
  check reflect    -- bash scripts/check-reflection.sh
  # The script list is that script's, not this one's, and `lein lint-shellcheck` runs the
  # same file — one list, so it cannot be complete for one caller and short for the
  # other. It also checks itself against the tree, both directions.
  check shellcheck -- bash scripts/lint-shellcheck.sh
}

lane_b() {
  check kondo      -- clj-kondo --lint src test bench
  check unused     -- python3 scripts/check-unused-publics.py
}

# The prose row runs check-prose.py's tests and then the check.  Both run, and either
# one failing fails the row.
# shellcheck disable=SC2317,SC2329  # invoked through check's "$@"
prose_check() {
  local rc=0
  python3 scripts/test_check_prose.py || rc=1
  python3 scripts/check-prose.py || rc=1
  return "$rc"
}

# The fork-trust row needs vaelii/.github's check-authorship.py, which lint.yml checks out
# at the commit SHA authorship.yml names.  A local run without CI_FORK_TRUST_CHECKER skips
# the row and says how to supply the checker.  On CI an unset CI_FORK_TRUST_CHECKER fails
# the row, so a missing checkout cannot pass as a skip.
# shellcheck disable=SC2317,SC2329  # invoked through check's "$@"
fork_trust_check() {
  if [[ -n "${CI_FORK_TRUST_CHECKER:-}" ]]; then
    python3 scripts/test_ci_fork_trust.py
    return
  fi
  if [[ -n "${CI:-}" ]]; then
    echo "fork-trust: CI_FORK_TRUST_CHECKER is unset on CI, so lint.yml's vaelii/.github checkout is missing"
    return 1
  fi
  echo "fork-trust: skipped; set CI_FORK_TRUST_CHECKER to a copy of vaelii/.github's actions/authorship/check-authorship.py"
}

lane_c() {
  check glossary   -- bash scripts/lint-glossary.sh
  check versions   -- bash scripts/lint-versions.sh
  check links      -- python3 scripts/check-doc-links.py --public-docs
  check drift      -- python3 scripts/check-doc-drift.py
  check conflicts  -- bash scripts/lint-conflict-markers.sh
  check prose      -- prose_check
  check derived    -- python3 scripts/check-derived-state.py
  check doc-size   -- python3 scripts/check-doc-size.py
  check perf-owed  -- python3 scripts/test_perf_owed.py
  check fork-trust -- fork_trust_check
}

# Every check `report` waits for.  Checks it first sees in the same poll print in
# this order.
readonly -a CHECKS=(glossary versions links drift conflicts
                    kondo cljfmt shellcheck reflect unused prose derived doc-size perf-owed
                    fork-trust)

lint_run() {
  emit "$(ui_rule "$COLS" lint "${#CHECKS[@]} checks · 3 lanes · $(revision_brief)")"

  LANE_PIDS=()
  if [[ "${LINT_SERIAL:-0}" == "1" ]]; then
    # One lane, cheapest first, so rows still appear early.
    { lane_c; lane_b; lane_a; } & LANE_PIDS=($!)
  else
    lane_a & LANE_PIDS+=($!)
    lane_b & LANE_PIDS+=($!)
    lane_c & LANE_PIDS+=($!)
  fi

  (( LIVE )) && printf '\033[?25l'
  report
  (( LIVE )) && printf '\033[?25h'
  wait "${LANE_PIDS[@]}" 2>/dev/null

  # The verdict line opens `lint: <pass>/<total>`, which `lein gate`, vaelii-top and the
  # ledger row below read; the wall time follows it after ` · `.
  total=$((pass + fail))
  if [[ $fail -eq 0 ]]; then
    VERDICT=$(printf 'lint: %d/%d clean' "$pass" "$total")
    emit "$U_BOLD$U_OK$VERDICT$U_OFF$U_MUTED · $(ui_dur $((SECONDS - LINT_T0)))$U_OFF"
    return 0
  fi
  VERDICT=$(printf 'lint: %d/%d — %s FAILED' "$pass" "$total" "${failed_labels[*]}")
  emit "$U_BOLD$U_ERR$VERDICT$U_OFF$U_MUTED · $(ui_dur $((SECONDS - LINT_T0)))$U_OFF"
  return 1
}

# A live row is restored however the run ends, ^C included.
(( LIVE )) && trap 'printf "\033[?25h"; rm -f "$DIR"/* 2>/dev/null; rmdir "$DIR" 2>/dev/null' EXIT

runlog_start
revision_header lint >"$LOG"
LINT_T0=$SECONDS
lint_run
rc=$?

# `latest` is a convenience and never a source of truth — a concurrent lint
# repoints it, which is gate.sh's note about its own.
ln -sfn "$(basename "$LOG")" "$LINT_ROOT/latest" 2>/dev/null || true
runlog_prune "$LINT_ROOT" "${LINT_KEEP_RUNS:-40}"

[[ $rc -eq 0 ]] && state=passed || state=failed
runlog_record lint - "$state" "${VERDICT#lint: }" "$LOG"
exit "$rc"
}
