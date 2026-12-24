#!/usr/bin/env bash
# scripts/lint-shellcheck.sh — shellcheck over this repo's shell scripts.
#
# THE SCRIPT LIST LIVES HERE AND ONLY HERE.  `lein lint` (via scripts/lint.sh) and the
# granular `lein lint-shellcheck` both run this file, so the list cannot say one
# thing to one caller and another thing to the other.  A list stated twice is
# one that drifts, and the drift is silent: the entry point reading the shorter
# list reports the same clean row over fewer scripts.
#
# Named one by one rather than globbed, so adding a script is a decision — and so
# the list has to be kept.  A script missing from it is one nothing checks, which
# is how a `mktemp -t` form that works on BSD and dies on GNU coreutils reaches a
# runner.  Add the file here in the same commit that adds the file; the
# completeness check below fails until you do.
#
# WITHHOLDING A SCRIPT FROM THE RELEASE MEANS EDITING THIS LIST TOO.  The list
# is checked against the tree it runs in, and the release tree is not this one:
# the cut can hold a script back as dev-only, and this file ships either way.  A
# name left here for a script the cut withholds fails `lein lint` on the public
# repo — where it is a required check, so it blocks every pull request — and the
# failure names a file whoever reads it cannot find, having never had it.  Take
# the entry out in the same change that makes the script dev-only.  Nothing under
# scripts/ is withheld today, which is why the two lists agree by having nothing
# to disagree about.
{ # one brace group, read whole before it runs: scripts/lint-shellcheck.sh says why
set -uo pipefail

ROOT="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
cd "$ROOT" || exit 1

SCRIPTS=(
  scripts/lint.sh
  scripts/lint-glossary.sh
  scripts/lint-versions.sh
  scripts/lint-shellcheck.sh
  scripts/lint-conflict-markers.sh
  scripts/check-reflection.sh
  scripts/asp-namespaces.sh
  scripts/ci-perf-plan.sh
  scripts/ci-shard.sh
  scripts/ci-fork-trust.sh
  scripts/ci-history-ingest.sh
  scripts/ci-verdicts-junit.sh
  scripts/ci-weights.sh
  scripts/check-breaking-siblings.sh
  scripts/coverage.sh
  scripts/gate.sh
  scripts/perf.sh
  scripts/perf-ab.sh
  scripts/test-backends.sh
  scripts/test-sweeps.sh
  scripts/test-matrix.sh
  scripts/test-parallel.sh
  scripts/test-full-kb.sh
  scripts/test-selector.sh
  scripts/test-shuffle.sh
  scripts/lib/failed-selectors.sh
  scripts/lib/ns-timings.sh
  scripts/lib/perf-report.sh
  scripts/lib/revision.sh
  scripts/lib/runlog.sh
  scripts/runlog-backfill.sh
  scripts/lib/slots.sh
  scripts/lib/suite-configs.sh
  scripts/lib/shard-rows.sh
  scripts/lib/suite-marks.sh
  scripts/lib/ui.sh
  scripts/update-badges.sh
  scripts/link-checkouts.sh
  scripts/run-bench-caches.sh
  scripts/stage-mine.sh
  scripts/lib/start.sh
  scripts/start-vaelii.sh
  scripts/start-vaelii-dev.sh
  scripts/start-vaelii-server.sh
  scripts/upgrade-kb.sh
)

if ! command -v shellcheck >/dev/null 2>&1; then
  echo "shellcheck not found on PATH." >&2
  echo "Install: brew install shellcheck (macOS), or your distro's shellcheck package" >&2
  exit 127
fi

# Both directions, because each fails silently on its own.  A list naming a
# script the tree no longer has leaves shellcheck reading a shorter list; a script
# the tree has and the list does not is the one nothing checks.  Neither shows
# up in shellcheck's own exit status, which is why they are asked here.
drift=0

for f in "${SCRIPTS[@]}"; do
  [[ -f "$f" ]] && continue
  echo "lint-shellcheck: $f is in the list and not in the tree — drop it here." >&2
  drift=1
done

# Every shell script under scripts/ must be in the list.  That is the whole of
# them: nothing tracked outside this directory ends in .sh, and a new one added
# elsewhere is a decision to state here rather than one to infer.
while IFS= read -r f; do
  # A process substitution, not a pipe: grep -q exits at its first match, printf's
  # next write then fails with SIGPIPE, and under pipefail that fails the test even
  # though the name matched.
  grep -qxF "$f" < <(printf '%s\n' "${SCRIPTS[@]}") && continue
  echo "lint-shellcheck: $f is a shell script nothing checks — add it to SCRIPTS in $0." >&2
  drift=1
done < <(find scripts -name '*.sh' | sort)

# EVERY SCRIPT OUTSIDE scripts/lib/ IS ONE BRACE GROUP, ending in `exit` or `exec`.  Bash
# reads a script a buffer at a time as it runs it, so an in-place write to the file (an
# editor's save, `sed -i`) reaches a run already going: the run resumes at its old byte
# offset in the new text, and a matrix that finished its suites dies in its report with a
# syntax error.  A brace group is one command, which bash parses whole before running any
# of it, and the `exit` or `exec` at its end stops bash before it reads past the group.
# The libraries are exempt: `source` reads the whole file at once, and an `exit` in one
# would end the script that sourced it.
for f in "${SCRIPTS[@]}"; do
  [[ "$f" == scripts/lib/* ]] && continue
  tail2=$(grep -v '^[[:space:]]*$' "$f" | tail -2)
  if grep -q '^{ # ' "$f" && [[ "${tail2##*$'\n'}" == "}" ]] \
     && [[ "${tail2%%$'\n'*}" =~ ^(exit|exec)([[:space:]]|$) ]]; then
    continue
  fi
  echo "lint-shellcheck: $f is not one \`{ # …\` group ending in exit or exec — see $0." >&2
  drift=1
done

# A `$NAME` written directly before a non-ASCII character, `$GREEN` before `✓`, is
# unbound under a locale that is not UTF-8: bash reads the character's first byte as part
# of the name, and `set -u` kills the script.  Write `${GREEN}✓`.
while IFS= read -r hit; do
  echo "lint-shellcheck: $hit — brace the variable before a non-ASCII character." >&2
  drift=1
done < <(LC_ALL=C grep -nE '\$[A-Za-z_][A-Za-z0-9_]*[^ -~[:space:]]' "${SCRIPTS[@]}")

(( drift == 0 )) || exit 1

shellcheck "${SCRIPTS[@]}" || exit
echo "shellcheck: ${#SCRIPTS[@]} scripts, no findings"
exit
}
