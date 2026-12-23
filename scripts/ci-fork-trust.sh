#!/usr/bin/env bash
# scripts/ci-fork-trust.sh — whether history-pr.yml records a fork pull request's run.
#
#   scripts/ci-fork-trust.sh      (every input from the environment)
#
# Prints `vouched=<head repository>` when every condition below holds, and `vouched=`
# with a `::notice::` naming the first condition that failed otherwise. The line also
# goes to $GITHUB_OUTPUT when that is set. The conditions, in order:
#
#   0. TRUST_HEAD_REPO is on TRUST_FORKS, a space-separated list of OWNER/REPO compared
#      case-insensitively. It is checked before any API read, and an empty or unset list
#      vouches for nothing. The authorship check admits a commit by the account GitHub
#      resolves from the commit's email, so a forker can commit under an admitted
#      contributor's email. A commit cannot place itself in a listed repository.
#   a. Exactly one open pull request in TRUST_REPO has TRUST_HEAD_OWNER:TRUST_HEAD_BRANCH
#      as its head, its head repository is TRUST_HEAD_REPO, and its head commit is
#      TRUST_HEAD_SHA, the commit the run tested. A pull request whose head moved on is
#      not vouched for: a newer head's checks say nothing about the older run. The pull
#      request is a draft. Draft limits which runs are recorded and is not a trust
#      boundary, since a fork's author can mark a pull request draft; the allowlist and
#      the authorship check are the trust. Its base ref is recorded for (b) and (c).
#   b. vaelii/.github's check-authorship.py, at TRUST_CHECKER, exits 0 for
#      `--pr <number> --repo TRUST_REPO --base <base> --head-sha TRUST_HEAD_SHA`. The
#      checker reads the commits and AUTHORS.roster at the base ref recorded in (a) over
#      the API. `--pr` is always passed: without it, on an event with no top-level
#      pull_request, the checker exits 0 having read nothing. `--head-sha` requires the
#      commit list to be one page ending at TRUST_HEAD_SHA, so a head pushed while the
#      list is read cannot substitute other commits for the ones tested. Exit 1 is a
#      rejected identity, exit 2 a pull request that could not be checked, and neither
#      vouches.
#   c. After (b) the pull request is still open, its head is still TRUST_HEAD_SHA, its
#      base ref is unchanged and it is still a draft, so the commits checked are the
#      commits tested.
#   d. The newest check run named DCO on TRUST_HEAD_SHA posted by the DCO app (app slug
#      `dco`) concluded `success`. A check run from any other app is ignored, whatever
#      its name: a fork's own workflow can post a job named DCO.
#
# Any API read that fails is a failed condition: the answer is `vouched=` and the exit
# status is 0. A fork's run that cannot be vouched for is not recorded, and that is not an
# error in this workflow. Every input arrives through the environment and reaches the
# API only URL-encoded, so a branch name is never part of a command's text.
#
# Inputs: TRUST_REPO, TRUST_HEAD_SHA, TRUST_HEAD_REPO, TRUST_HEAD_OWNER, TRUST_HEAD_BRANCH,
# TRUST_CHECKER, TRUST_FORKS, GITHUB_TOKEN (or GH_TOKEN), GITHUB_API_URL (default
# https://api.github.com). Needs curl, jq and python3.
{ # one brace group, read whole before it runs: scripts/lint-shellcheck.sh says why
set -euo pipefail

api_url=${GITHUB_API_URL:-https://api.github.com}
api_url=${api_url%/}
token=${GITHUB_TOKEN:-${GH_TOKEN:-}}

answer() {
  printf 'vouched=%s\n' "$1"
  if [[ -n "${GITHUB_OUTPUT:-}" ]]; then printf 'vouched=%s\n' "$1" >> "$GITHUB_OUTPUT"; fi
}

refuse() {
  echo "::notice::fork run not recorded: $1"
  answer ""
  exit 0
}

# GET one API path into stdout. The token goes to curl through its config on stdin, never
# on its command line.
get() {
  printf 'header = "Authorization: Bearer %s"\n' "$token" |
    curl --config - --fail --silent --show-error --location --max-time 30 \
      --header 'Accept: application/vnd.github+json' \
      --header 'X-GitHub-Api-Version: 2022-11-28' \
      --header 'User-Agent: vaelii-history-pr' \
      "$api_url$1"
}

uri() { jq -rn --arg v "$1" '$v | @uri'; }

for name in TRUST_REPO TRUST_HEAD_SHA TRUST_HEAD_REPO TRUST_HEAD_OWNER TRUST_HEAD_BRANCH TRUST_CHECKER; do
  [[ -n "${!name:-}" ]] || refuse "$name is not set"
done
[[ -n "$token" ]] || refuse "GITHUB_TOKEN is not set"
[[ "$TRUST_HEAD_SHA" =~ ^[0-9a-f]{40}$ ]] || refuse "TRUST_HEAD_SHA is not a commit SHA"
repo_re='^[A-Za-z0-9_.-]+/[A-Za-z0-9_.-]+$'
[[ "$TRUST_REPO" =~ $repo_re ]] || refuse "TRUST_REPO is not OWNER/REPO"
[[ "$TRUST_HEAD_REPO" =~ $repo_re ]] || refuse "TRUST_HEAD_REPO is not OWNER/REPO"
[[ -f "$TRUST_CHECKER" ]] || refuse "TRUST_CHECKER is not a file"

# The fork allowlist, before any API read. An empty or unset list vouches for nothing.
read -ra forks <<<"${TRUST_FORKS:-}"
(( ${#forks[@]} > 0 )) || refuse "TRUST_FORKS lists no fork repository"
shopt -s nocasematch
listed=0
for fork in "${forks[@]}"; do
  if [[ "$fork" == "$TRUST_HEAD_REPO" ]]; then listed=1; break; fi
done
shopt -u nocasematch
(( listed )) || refuse "$TRUST_HEAD_REPO is not in TRUST_FORKS"

# a. The one open pull request this run belongs to, at the commit it tested.
pulls=$(get "/repos/$TRUST_REPO/pulls?state=open&head=$(uri "$TRUST_HEAD_OWNER:$TRUST_HEAD_BRANCH")&per_page=100") ||
  refuse "the open pull requests could not be read"
count=$(jq 'length' <<<"$pulls") || refuse "the open pull requests did not parse"
[[ "$count" == 1 ]] || refuse "$count open pull requests have this run's head branch, not exactly one"
number=$(jq -r '.[0].number | numbers' <<<"$pulls") || refuse "the pull request has no number"
[[ "$number" =~ ^[0-9]+$ ]] || refuse "the pull request has no number"
[[ "$(jq -r '.[0].head.repo.full_name // ""' <<<"$pulls")" == "$TRUST_HEAD_REPO" ]] ||
  refuse "pull request #$number's head repository is not $TRUST_HEAD_REPO"
[[ "$(jq -r '.[0].head.sha // ""' <<<"$pulls")" == "$TRUST_HEAD_SHA" ]] ||
  refuse "pull request #$number's head is not the commit this run tested"
[[ "$(jq -r '.[0].draft == true' <<<"$pulls")" == true ]] ||
  refuse "pull request #$number is not a draft"
base=$(jq -r '.[0].base.ref // ""' <<<"$pulls") || refuse "pull request #$number has no base ref"
[[ -n "$base" ]] || refuse "pull request #$number has no base ref"

# b. The authorship check, over the pull request's commits and its base ref's AUTHORS.roster.
status=0
GITHUB_TOKEN=$token GITHUB_API_URL=$api_url \
  python3 "$TRUST_CHECKER" --pr "$number" --repo "$TRUST_REPO" \
    --base "$base" --head-sha "$TRUST_HEAD_SHA" >&2 || status=$?
case $status in
  0) ;;
  1) refuse "the authorship check rejected pull request #$number (check-authorship.py exited 1)" ;;
  2) refuse "pull request #$number's authorship could not be checked (check-authorship.py exited 2)" ;;
  *) refuse "check-authorship.py exited $status for pull request #$number" ;;
esac

# c. The commits checked are the commits tested.
meta=$(get "/repos/$TRUST_REPO/pulls/$number") || refuse "pull request #$number could not be re-read"
[[ "$(jq -r '.state // ""' <<<"$meta")" == open ]] ||
  refuse "pull request #$number closed during the authorship check"
[[ "$(jq -r '.head.sha // ""' <<<"$meta")" == "$TRUST_HEAD_SHA" ]] ||
  refuse "pull request #$number's head moved during the authorship check"
[[ "$(jq -r '.base.ref // ""' <<<"$meta")" == "$base" ]] ||
  refuse "pull request #$number's base branch changed during the authorship check"
[[ "$(jq -r '.draft == true' <<<"$meta")" == true ]] ||
  refuse "pull request #$number left draft during the authorship check"

# d. The DCO app's newest check run on the tested commit. Every page is read, so a pile of
# runs posted by other apps cannot push the DCO app's off the end.
dco='[]' page=1 seen=0
while :; do
  body=$(get "/repos/$TRUST_REPO/commits/$TRUST_HEAD_SHA/check-runs?check_name=DCO&filter=all&per_page=100&page=$page") ||
    refuse "the check runs on the tested commit could not be read"
  total=$(jq '.total_count | numbers' <<<"$body") || refuse "the check runs did not parse"
  got=$(jq '.check_runs | length' <<<"$body") || refuse "the check runs did not parse"
  dco=$(jq --argjson acc "$dco" '$acc + [.check_runs[] | select(.name == "DCO" and .app.slug == "dco")]' <<<"$body") ||
    refuse "the check runs did not parse"
  seen=$((seen + got))
  (( seen < total )) || break
  (( got > 0 && page < 10 )) || refuse "only $seen of $total check runs on the tested commit could be read"
  page=$((page + 1))
done
conclusion=$(jq -r 'max_by(.id) | .conclusion // "none"' <<<"$dco")
[[ "$dco" != '[]' ]] || refuse "the DCO app posted no check run on the tested commit"
[[ "$conclusion" == success ]] || refuse "the DCO app's check run on the tested commit concluded $conclusion"

answer "$TRUST_HEAD_REPO"
exit 0
}
