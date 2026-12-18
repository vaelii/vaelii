#!/usr/bin/env bash
# scripts/ci-history-ingest.sh — one CI run's shard verdicts as greenshift history, a
# store per leg.
#
#   scripts/ci-history-ingest.sh <greenshift> <dir> <store-dir> [ingest option...]
#
# For each leg, `memory` and `disk`, scripts/ci-verdicts-junit.sh converts the
# `<dir>/verdicts-<leg>-<shard>.tsv` files to `<dir>/junit-<leg>.xml`, and
# `<greenshift> ingest` records the report into `<store-dir>/history-<leg>.sqlite` as a
# run with source `lein-<leg>`.  The ingest options (`--commit <sha>`, `--branch <name>`)
# go to every ingest.  greenshift keys the run by GITHUB_RUN_ID and GITHUB_RUN_ATTEMPT
# from the environment, so the caller sets those to the run the verdicts came from.
#
# The converter says whether each leg is full or partial.  A partial leg goes in with
# `--partial`, which `greenshift select` never counts as a full run; the converter's
# header lists what makes a leg partial.  A leg with no verdict file records nothing, so
# a run that ran no suite leg leaves no store.
#
# A leg that fails to convert or ingest prints a GitHub `::warning::` and is skipped, and
# a failed ingest's store is removed, so the other leg's store still stands.  The exit
# status is 0 then; usage errors exit 2.  A relative <dir> keeps the report paths
# greenshift records relative, which is what a published history should carry.
# Both history jobs (.github/workflows/test.yml and history-pr.yml) run this file.
{ # one brace group, read whole before it runs: scripts/lint-shellcheck.sh says why
set -euo pipefail

usage() { echo "usage: scripts/ci-history-ingest.sh <greenshift> <dir> <store-dir> [ingest option...]" >&2; exit 2; }
[[ $# -ge 3 ]] || usage
gs=$1 dir=$2 stores=$3
shift 3
[[ -x "$gs" ]] || { echo "ci-history-ingest: $gs is not an executable" >&2; exit 2; }
[[ -d "$dir" ]] || { echo "ci-history-ingest: $dir is not a directory" >&2; exit 2; }

here=$(dirname "${BASH_SOURCE[0]}")
mkdir -p "$stores"
for leg in memory disk; do
  rc=0
  mark=$("$here/ci-verdicts-junit.sh" "$leg" "$dir" "$dir/junit-$leg.xml") || rc=$?
  if [ "$rc" -ne 0 ]; then
    echo "::warning::no $leg verdicts to record (scripts/ci-verdicts-junit.sh exited $rc)"
    continue
  fi
  partial=()
  if [ "$mark" = partial ]; then partial=(--partial); fi
  rc=0
  "$gs" ingest "$dir/junit-$leg.xml" --db "$stores/history-$leg.sqlite" \
    --source "lein-$leg" "${partial[@]}" "$@" || rc=$?
  if [ "$rc" -ne 0 ]; then
    echo "::warning::$leg verdicts not recorded (greenshift ingest exited $rc)"
    rm -f "$stores/history-$leg.sqlite"
  fi
done
exit 0
}
