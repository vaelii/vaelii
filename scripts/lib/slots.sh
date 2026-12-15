#!/usr/bin/env bash
# scripts/lib/slots.sh — how the suite runners share the box: how many JVMs one spins up by
# default, which checkout runs the heavy ones, and the one-matrix-at-a-time lock.
#
# The slot count first: how many JVMs a suite runner spins up in parallel by default.
# One place holds it so the two runners cannot drift: `test-parallel.sh` shards the
# namespaces, `test-matrix.sh` fans out the configurations, and both size their fan-out
# from here.
#
# The rule is three terms:
#
#   slots = min(base − (vaelii JVMs already running), memory)        floored at 1
#   memory = max(the term below, SLOTS_MIN_PARALLEL)                (3 by default)
#   base  = P − 2, and on Apple Silicon at most 3/4 of all cores
#
#   - **base.**  P counts the cores of every tier macOS does not name `Efficiency`
#     (`hw.perflevel<i>.name`): 8 on an 8P + 2E chip, and 36 on one with 12 Super and 24
#     Performance cores.  Two are held back for the concurrent `lint` stage and the OS.  A
#     test JVM takes about 4/3 cores over a run, with its GC and JIT threads, hence the 3/4:
#     6 slots on 8P + 2E, where the excess runs on the E-cores, and 27 on 12S + 24P.  Where
#     the tiers have no name P is `hw.perflevel0`'s count, and with no tiers (an Intel Mac,
#     Linux) base is `ncpu` or `nproc` − 2.
#   - **minus the vaelii JVMs already up.**  This is a shared checkout (several writers in one
#     tree) beside sibling checkouts, so a bench, a dev REPL or another `lein gate` is often already
#     eating cores.  Each such JVM is a slot this run should not also claim, so the count is
#     load-aware rather than a constant.
#   - **memory.**  The term counts how many more test JVMs fit in the memory the OS can
#     hand out, less MEMORY_RESERVE_GIB, at `test_jvm_kib` each.  Each running vaelii JVM is
#     charged the part of that charge it does not hold yet, because its heap grows over a
#     run.  A box that also serves a large model has spare cores but not spare memory.
#     A model server grows with its requests' context, so the script that starts one
#     writes a memory claim (`memory_claims_kib`), and the term charges the part of the
#     claim the server does not hold yet.  When the JVMs need more memory than the box
#     has, macOS's jetsam ends processes with KILL, the largest first.  A suite and a
#     matrix read the term under `mem-admit` (below), so two starting together do not
#     both count the same free memory.
#
# `test-matrix.sh` runs `slots` configurations at once.  `test-parallel.sh` bounds its
# shards further (`suite_shards`): at most SUITE_MAX_SHARDS, and at least a third of base
# or 3, the share that leaves room for a matrix and a second suite.  The memory term
# lowers a count below that floor, and lowers a count named with `--jobs` too.
#
# The second and third terms make the answer depend on what else is running, so
# `default_slots` says so on stderr when either lowers the number, and prints nothing
# there on an idle box.  The count on stdout is the only thing a caller captures
# (`jobs=$(default_slots)`); the note is stderr.
#
# SLOTS_MIN_PARALLEL (3) is the floor the memory term cannot lower a runner below: a suite
# at one shard takes hours, so the floor trades the term's headroom for a run that
# finishes.  The load term still lowers the count, and a count named with --jobs stays as
# named.  1 restores the term's own floor.  SLOTS_MEM_WAIT=<seconds> makes `default_slots`
# and `suite_shards` wait that long for the term to admit two JVMs, polling every
# SLOTS_MEM_POLL seconds (30), and then use the floor; 0 (the default) starts at once.
# TEST_JVM_KIB overrides the memory one test JVM is admitted at.  The memory term's reads
# work in a sandboxed session: liveness is `ps -p`, and the footprint falls back to
# `footprint -p` when `top` is refused, so a session that cannot signal other processes
# still charges the claims.
#
# Sourced, never executed:
#   . scripts/lib/slots.sh

# vaelii JVMs already running — the project / bench / dev JVMs doing work, NOT the leiningen
# launcher that spawns each (it pairs with a project JVM already counted, and is a near-idle
# bootstrap parent).  `pgrep -f` matches the full argv and excludes itself, so a bash script,
# a `tail -f` on a log or this call is never counted; the `java.*vaelii` shape keeps it to
# JVMs.  A rough estimate across this checkout AND its siblings — erring toward fewer slots.
# The arguments are process groups whose JVMs are not counted: a running matrix passes its
# own configurations' groups, so it does not count its own JVMs as load.  It prints each
# JVM's resident memory in KiB, one line per JVM.
running_vaelii_jvms() {
  local pids pid row pg rss cmd skip=" $* "
  pids=$(pgrep -f 'java.*vaelii' 2>/dev/null) || pids=''
  for pid in $pids; do
    row=$(ps -o pgid=,rss=,command= -p "$pid" 2>/dev/null) || continue
    read -r pg rss cmd <<<"$row"
    case "$cmd" in
      *leiningen.core.main*) continue ;;   # the launcher parent; its project JVM is counted
    esac
    [[ "$skip" == *" $pg "* ]] || printf '%s\n' "$rss"
  done
}

# The memory the memory term leaves to the OS and to programs that start after the suite.
MEMORY_RESERVE_GIB=16

# The fewest slots a runner takes when the memory term would admit fewer.  A suite at one
# shard takes hours (27-32 min against 343 s at 6 shards on :default, 450 namespaces;
# 2026-09-13), so the floor trades the term's headroom for a run that finishes.  The load
# term still lowers the count, and a count named with --jobs stays as named.  1 restores
# the term's own floor.  On a box at its edge, the extra JVMs can push jetsam to end the
# largest process — the model server.
SLOTS_MIN_PARALLEL="${SLOTS_MIN_PARALLEL:-3}"
[[ "$SLOTS_MIN_PARALLEL" =~ ^[1-9][0-9]*$ ]] || SLOTS_MIN_PARALLEL=3

# test_jvm_kib prints the memory one test JVM is admitted at, in KiB: TEST_JVM_KIB when it
# is a positive integer.  Otherwise it prints three quarters of the heap ceiling the
# `:test` profile gives it (VAELII_TEST_HEAP, else 4g; project-env.clj) plus 1 GiB
# outside the heap.  The 20 test JVMs of one `lein gate` run peaked at 1.6-2.4 GiB
# resident under the 4g ceiling (2026-11-23).  A shard JVM read 2.7 GiB mid-run
# (2026-12-08).  The ceiling itself is charged at three quarters, and the 1 GiB outside it
# stays.
test_jvm_kib() {
  local heap=${VAELII_TEST_HEAP:-4g} kib
  if [[ "${TEST_JVM_KIB:-}" =~ ^[1-9][0-9]*$ ]]; then
    printf '%s\n' "$TEST_JVM_KIB"
    return
  fi
  case "$heap" in
    *[gG]) kib=$(( ${heap%?} * 1048576 )) ;;
    *[mM]) kib=$(( ${heap%?} * 1024 )) ;;
    *[kK]) kib=${heap%?} ;;
    *)     kib=$(( heap / 1024 )) ;;
  esac
  printf '%s\n' $(( kib * 3 / 4 + 1048576 ))
}

# available_kib prints the memory the OS can hand out now, in KiB: MemAvailable on Linux,
# and on macOS what `vm_stat_available_kib` reads off `vm_stat`.  It prints nothing where
# neither reads.
available_kib() {
  if [[ -r /proc/meminfo ]]; then
    awk '/^MemAvailable:/ { print $2; exit }' /proc/meminfo
  elif command -v vm_stat >/dev/null; then
    vm_stat | vm_stat_available_kib
  fi
}

# vm_stat_available_kib reads `vm_stat` on stdin and prints, in KiB, the free, file-backed
# and purgeable pages less the pages the compressor occupies, floored at 0.  Inactive pages
# are left out: an idle GPU process's wired pages become inactive, and the OS compresses
# them rather than hand them out.  The compressor's pages are memory running processes
# hold, and a model server whose weights the OS compressed answers no request until it
# reads them back.  On 2026-11-29 the compressor occupied 117 GiB beside 121 GiB of free,
# file-backed and purgeable pages, and the model server on the box stopped answering.
vm_stat_available_kib() {
  awk '/page size of/ { for (i = 1; i <= NF; i++) if ($i ~ /^[0-9]+$/) size = $i }
       /^(Pages free|File-backed pages|Pages purgeable):/ { gsub(/\./, "", $NF); pages += $NF }
       /^Pages occupied by compressor:/ { gsub(/\./, "", $NF); pages -= $NF }
       END { if (size) { kib = pages * size / 1024; printf "%d\n", (kib < 0 ? 0 : kib) } }'
}

# memory_slots <resident KiB, one line per running vaelii JVM> prints how many more test
# JVMs the memory term admits, or nothing when available_kib reads nothing.
memory_slots() {
  local avail per owed=0 rss n
  per=$(test_jvm_kib)
  avail=$(available_kib)
  [[ "$avail" =~ ^[0-9]+$ ]] || return 0
  for rss in $1; do
    (( rss < per )) && owed=$((owed + per - rss))
  done
  n=$(( (avail - MEMORY_RESERVE_GIB * 1048576 - owed - $(memory_claims_kib)) / per ))
  (( n < 0 )) && n=0
  printf '%s\n' "$n"
}

# memory_claims_kib prints, in KiB, the memory the claimants in `memory-claims/` under
# `box_state_dir` may still take.  A claim is a file holding `<pid> <GiB>`: that process
# may grow to <GiB>.  Each claim whose pid is alive is charged its GiB less the larger of
# the pid's `footprint_kib` and its RSS, floored at 0, and a claim whose pid is gone is
# charged nothing.  `footprint -p`'s phys_footprint can report less than the resident
# memory a process holds, so a server already past its claim charges no headroom.
memory_claims_kib() {
  local dir f pid gib fp rss total=0
  dir=$(box_state_dir) || { echo 0; return 0; }
  for f in "$dir"/memory-claims/*; do
    [[ -f "$f" ]] || continue
    read -r pid gib <"$f" || continue
    [[ "$pid" =~ ^[0-9]+$ && "$gib" =~ ^[0-9]+$ ]] || continue
    # ps, not `kill -0`: a sandboxed session may not signal another session's process,
    # and `kill -0` then fails with EPERM and the claim reads as dead.
    ps -p "$pid" >/dev/null 2>&1 || continue
    fp=$(footprint_kib "$pid")
    rss=$(ps -o rss= -p "$pid" 2>/dev/null | tr -d ' ')
    [[ "$rss" =~ ^[0-9]+$ ]] && (( rss > fp )) && fp=$rss
    (( fp < gib * 1048576 )) && total=$((total + gib * 1048576 - fp))
  done
  echo "$total"
}

# live_claims prints one line per claim in `memory-claims/` whose pid is alive:
# `<name> <pid> <cap GiB>`.  The note reads these; it does not call footprint.
live_claims() {
  local dir f pid gib
  dir=$(box_state_dir) || return 0
  for f in "$dir"/memory-claims/*; do
    [[ -f "$f" ]] || continue
    read -r pid gib <"$f" || continue
    [[ "$pid" =~ ^[0-9]+$ && "$gib" =~ ^[0-9]+$ ]] || continue
    ps -p "$pid" >/dev/null 2>&1 || continue
    printf '%s %s %s\n' "${f##*/}" "$pid" "$gib"
  done
}

# footprint_kib <pid> prints the memory <pid> holds in KiB, its compressed and swapped pages
# included: top's MEM on macOS, VmRSS + VmSwap on Linux.  A sandboxed session cannot run
# `top` (the sandbox refuses it), so that path falls back to `footprint -p`'s
# phys_footprint in bytes, then to ps's RSS, which is resident only and under-reports.
footprint_kib() {
  local kib
  if [[ -r /proc/$1/status ]]; then
    awk '/^(VmRSS|VmSwap):/ { k += $2 } END { print k + 0 }' "/proc/$1/status"
    return
  fi
  kib=$(top -l 1 -pid "$1" -stats mem 2>/dev/null | awk '
    END { n = $1 + 0; u = substr($1, match($1, /[BKMGT]/), 1)
          m = (u == "B") ? 1 / 1024 : (u == "M") ? 1024 : (u == "G") ? 1048576 : (u == "T") ? 1073741824 : 1
          printf "%d\n", n * m }')
  if [[ "$kib" =~ ^[1-9][0-9]*$ ]]; then
    printf '%s\n' "$kib"
    return
  fi
  kib=$(footprint -p "$1" -f bytes 2>/dev/null | awk '/Footprint:/ {
    for (i = 1; i < NF; i++)
      if ($(i + 1) == "B" && $i ~ /^[0-9]+$/) { printf "%d\n", $i / 1024; exit } }')
  if [[ ! "$kib" =~ ^[1-9][0-9]*$ ]]; then
    kib=$(ps -o rss= -p "$1" 2>/dev/null | tr -d ' ')
  fi
  printf '%s\n' "${kib:-0}"
}

# slot_base prints the base of the rule above.
slot_base() {
  local tiers all='' p=0 i n name base
  tiers=$(sysctl -n hw.nperflevels 2>/dev/null) || tiers=''
  if [[ "$tiers" =~ ^[1-9][0-9]*$ ]]; then
    for ((i = 0; i < tiers; i++)); do
      n=$(sysctl -n "hw.perflevel$i.logicalcpu" 2>/dev/null) || continue
      name=$(sysctl -n "hw.perflevel$i.name" 2>/dev/null) || name=''
      # an unnamed tier counts only as the first, which is the fastest
      if [[ -z "$name" ]]; then (( i == 0 )) && p=$((p + n))
      elif [[ "$name" != Efficiency ]]; then p=$((p + n)); fi
    done
  fi
  all=$(sysctl -n hw.ncpu 2>/dev/null) || all=''
  [[ -n "$all" ]] || all=$(nproc 2>/dev/null) || all=''
  [[ -n "$all" ]] || all=4
  if (( p > 0 )); then
    base=$((p - 2))
    (( base > all * 3 / 4 )) && base=$((all * 3 / 4))
  else
    base=$((all - 2))
  fi
  (( base < 1 )) && base=1
  printf '%s\n' "$base"
}

# slots_beside [pgid…] prints `<slots> <running> <base> <memory>`: the rule above, with the
# JVMs in those process groups left out of `running`, and `-` for a memory the OS does not
# report.  A running matrix re-reads it (scripts/test-matrix.sh).
# shellcheck disable=SC2120  # scripts/test-matrix.sh passes the process groups
slots_beside() {
  local base; base=$(slot_base)
  local jvms; jvms=$(running_vaelii_jvms "$@")
  local running=0; [[ -z "$jvms" ]] || running=$(wc -l <<<"$jvms" | tr -d ' ')
  local memory; memory=$(memory_slots "$jvms")
  # the memory term cannot lower a runner below SLOTS_MIN_PARALLEL; the load term still can
  local eff=$memory
  [[ -n "$eff" ]] && (( eff < SLOTS_MIN_PARALLEL )) && eff=$SLOTS_MIN_PARALLEL
  local slots=$((base - running))
  [[ -n "$eff" ]] && (( eff < slots )) && slots=$eff
  (( slots < 1 )) && slots=1
  printf '%s %s %s %s\n' "$slots" "$running" "$base" "${memory:--}"
}

# SLOTS_MEM_WAIT is the longest, in seconds, a runner waits for the memory term to admit
# two test JVMs before it uses the floor of 1; 0 starts at once, as the rule did before
# the variable existed.  SLOTS_MEM_POLL is the wait's poll interval, in seconds.
SLOTS_MEM_WAIT="${SLOTS_MEM_WAIT:-0}"
SLOTS_MEM_POLL="${SLOTS_MEM_POLL:-30}"
[[ "$SLOTS_MEM_WAIT" =~ ^[0-9]+$ ]] || SLOTS_MEM_WAIT=0
[[ "$SLOTS_MEM_POLL" =~ ^[1-9][0-9]*$ ]] || SLOTS_MEM_POLL=30

# slots_wait_for_memory <memory term> waits while the term admits fewer than two test
# JVMs, up to SLOTS_MEM_WAIT seconds, polling slots_beside every SLOTS_MEM_POLL.  The
# callers re-read the rule after it returns.
slots_wait_for_memory() {
  local memory=$1 waited=0 step
  [[ "$memory" =~ ^[0-9]+$ ]] && (( memory < 2 )) || return 0
  (( SLOTS_MEM_WAIT > 0 )) || return 0
  printf 'slots: memory admits %d more test JVM(s); waiting up to %ds for 2 (SLOTS_MEM_WAIT)\n' \
    "$memory" "$SLOTS_MEM_WAIT" >&2
  while (( waited < SLOTS_MEM_WAIT )); do
    step=$SLOTS_MEM_POLL
    (( step > SLOTS_MEM_WAIT - waited )) && step=$(( SLOTS_MEM_WAIT - waited ))
    slot_pause "$step"
    waited=$(( waited + step ))
    read -r _ _ _ memory < <(slots_beside)
    [[ "$memory" =~ ^[0-9]+$ ]] && (( memory >= 2 )) && break
  done
  if [[ "$memory" =~ ^[0-9]+$ ]] && (( memory >= 2 )); then
    printf 'slots: memory admits %d more test JVM(s) after %ds\n' "$memory" "$waited" >&2
  else
    printf 'slots: memory still admits %s more test JVM(s) after %ds\n' "${memory:--}" "$waited" >&2
  fi
  return 0
}

# slots_beside_waited prints slots_beside's line, waiting first while the memory term
# admits fewer than two test JVMs (SLOTS_MEM_WAIT).
slots_beside_waited() {
  local slots running base memory
  read -r slots running base memory < <(slots_beside)
  if [[ "$memory" =~ ^[0-9]+$ ]] && (( memory < 2 )); then
    slots_wait_for_memory "$memory"
    read -r slots running base memory < <(slots_beside)
  fi
  printf '%s %s %s %s\n' "$slots" "$running" "$base" "$memory"
}

default_slots() {
  local slots running base memory
  read -r slots running base memory < <(slots_beside_waited)

  slots_note "$slots" "$running" "$base" "$memory"
  printf '%s\n' "$slots"
}

# largest_vaelii_jvm prints `<KiB> <command>` of the largest running vaelii JVM, the
# leiningen launchers left out as `running_vaelii_jvms` leaves them out.
largest_vaelii_jvm() {
  local pid rss cmd best_rss=0 best_cmd=''
  for pid in $(pgrep -f 'java.*vaelii' 2>/dev/null); do
    cmd=$(ps -o command= -p "$pid" 2>/dev/null) || continue
    case "$cmd" in *leiningen.core.main*) continue ;; esac
    rss=$(ps -o rss= -p "$pid" 2>/dev/null | tr -d ' ') || continue
    [[ "$rss" =~ ^[0-9]+$ ]] || continue
    if (( rss > best_rss )); then best_rss=$rss; best_cmd=$cmd; fi
  done
  [[ -n "$best_cmd" ]] && printf '%s %s\n' "$best_rss" "$best_cmd"
  return 0
}

# slots_note <count> <running> <base> <memory> says on stderr when the load or memory
# term applied.  When the memory term bound, it says why: the memory the OS can hand out
# beside the reserve, the model servers' claims and the largest vaelii JVM.
slots_note() {
  local avail
  if (( $2 > 0 )); then
    printf 'slots: %d vaelii JVM(s) already running — using %d (base %d on this box)\n' \
      "$2" "$1" "$3" >&2
  fi
  if [[ "$4" =~ ^[0-9]+$ ]] && (( $4 < $3 - $2 )); then
    avail=$(available_kib)
    printf 'slots: memory for %d more test JVM(s) of %d GiB — using %d' \
      "$4" $(( $(test_jvm_kib) / 1048576 )) "$1" >&2
    [[ "$avail" =~ ^[0-9]+$ ]] && printf ' (%d GiB available, %d GiB reserve)' \
      $(( avail / 1048576 )) "$MEMORY_RESERVE_GIB" >&2
    (( $4 < SLOTS_MIN_PARALLEL )) && printf ' — floor %d (SLOTS_MIN_PARALLEL)' \
      "$SLOTS_MIN_PARALLEL" >&2
    printf '\n' >&2
    slots_memory_why
  fi
}

# slots_memory_why names, on stderr, the live claims and the largest vaelii JVM — what the
# memory term charges beside the free memory — and warns when the claims plus the reserve
# reach the box's RAM.  It reads the claim files and ps, not footprint, so it costs no
# `top` per claimant.
slots_memory_why() {
  local claims name pid gib cap=0 first=1 memsize mem_gib jvm rss cmd tree=''
  claims=$(live_claims)
  if [[ -n "$claims" ]]; then
    printf 'slots: claims:' >&2
    while read -r name pid gib; do
      (( first )) || printf ',' >&2
      printf ' %s %d GiB (pid %s)' "$name" "$gib" "$pid" >&2
      first=0
      cap=$(( cap + gib ))
    done <<<"$claims"
    printf '\n' >&2
    memsize=$(sysctl -n hw.memsize 2>/dev/null) || memsize=''
    if [[ "$memsize" =~ ^[0-9]+$ ]]; then
      mem_gib=$(( memsize / 1073741824 ))
      if (( (cap + MEMORY_RESERVE_GIB) * 10 >= mem_gib * 9 )); then
        printf 'slots: the model servers guard %d of %d GiB with the %d GiB reserve — stop one or lower templates/*.claim to admit test JVMs\n' \
          "$cap" "$mem_gib" "$MEMORY_RESERVE_GIB" >&2
      fi
    fi
  fi
  jvm=$(largest_vaelii_jvm)
  if [[ -n "$jvm" ]]; then
    rss=${jvm%% *}; cmd=${jvm#* }
    case "$cmd" in
      *-classpath\ *) tree=${cmd#*-classpath }; tree=${tree%%:*} ;;
    esac
    case "$tree" in */test|*/src|*/dev-resources|*/resources) tree=${tree%/*} ;; esac
    if [[ -n "$tree" ]]; then
      printf 'slots: largest vaelii JVM: %d GiB (in %s)\n' \
        $(( rss / 1048576 )) "${tree/#"$HOME"/~}" >&2
    else
      printf 'slots: largest vaelii JVM: %d GiB (%s)\n' $(( rss / 1048576 )) "${cmd: -100}" >&2
    fi
  fi
  return 0
}

# The shard count past which a suite stops getting faster: its longest namespace sets the
# wall time from there.
SUITE_MAX_SHARDS=18

# suite_shards prints one sharded suite's default shard count: the slots, at most
# SUITE_MAX_SHARDS and at least TEST_MIN_JOBS (default: a third of base, or 3), and never
# more than the memory term admits.  With SLOTS_MEM_WAIT set it waits for the memory term
# first (slots_beside_waited).
suite_shards() {
  local slots running base memory least
  read -r slots running base memory < <(slots_beside_waited)
  least=$((base / 3)); (( least < 3 )) && least=3
  least=${TEST_MIN_JOBS:-$least}
  (( slots > SUITE_MAX_SHARDS )) && slots=$SUITE_MAX_SHARDS
  (( slots < least )) && slots=$least
  slots=$(memory_bound "$slots" "$memory")
  slots_note "$slots" "$running" "$base" "$memory"
  printf '%s\n' "$slots"
}

# memory_bound <count> <memory> prints the count held to the memory term's admission, with
# the term raised to SLOTS_MIN_PARALLEL first, or the count unchanged when <memory> is not
# a number.  A count below the floor that the caller named (--jobs) stays as named.
memory_bound() {
  local n=$1 m=$2
  [[ "$m" =~ ^[0-9]+$ ]] || { printf '%s\n' "$n"; return; }
  (( m < SLOTS_MIN_PARALLEL )) && m=$SLOTS_MIN_PARALLEL
  (( n > m )) && n=$m
  (( n < 1 )) && n=1
  printf '%s\n' "$n"
}

# ---- the heavy runs belong to the primary checkout ---------------------------------------
#
# A matrix, an axis sweep or `lein perf` in a linked worktree is a second fleet of JVMs
# beside the primary's, and every runner above drops to one slot when it counts them.  So
# these run from the primary, which also owns the one matrix lock below.  `lein perf --only`,
# limited to the checks a change needs, runs anywhere (scripts/perf.sh).  A separate
# clone is not a linked worktree and is not refused.  `ALLOW_WORKTREE_RUN=release` runs
# one anyway, for the release agent's runs in a scratch worktree at the carved sha; any
# other value is refused, because every other run goes in the primary on main.

# The repository's shared git directory, absolute: the primary's `.git`, from any worktree.
common_git_dir() {
  git rev-parse --path-format=absolute --git-common-dir 2>/dev/null
}

# require_primary <what> exits 3 in a linked worktree, naming the primary to run <what> from.
require_primary() {
  local own common
  own=$(git rev-parse --path-format=absolute --absolute-git-dir 2>/dev/null) || return 0
  common=$(common_git_dir) || return 0
  [[ "$own" == "$common" || "${ALLOW_WORKTREE_RUN:-}" == release ]] && return 0
  printf '%s runs from the primary checkout, %s, not from a linked worktree.\n' \
    "$1" "${common%/.git}" >&2
  printf '  Land the change, then run it there. ALLOW_WORKTREE_RUN=release is for the\n' >&2
  printf '  release agent'\''s runs at a carved sha only.\n' >&2
  exit 3
}

# ---- one matrix at a time, and a queue for the rest --------------------------------------
#
# Two matrices at once each run at one slot, so a second request does not start a second
# matrix.  An `--owed` request that finds one running appends its baseline to the queue
# and returns; the running matrix, as it ends, starts one more over the union of the
# queued baselines, at the primary's HEAD.  A running `--owed` matrix that sees the queue
# non-empty ends at its first verdict (scripts/test-matrix.sh, "ONE VERDICT, THEN MAKE
# ROOM").  The lock and the queue live in the shared git directory, so every worktree of
# the repository sees the same ones.
#
#   lock    `<pid> <revision> <epoch> <run dir>` of the matrix running now
#   queue   one `<commit> <selector> <requester>` line per request waiting for the next
#           matrix
#   red     `<epoch> <run dir>` of the last red matrix, until a green one; see below
#   jobs    the running matrix's slot count, set by `--set-jobs <n>` and re-read by its
#           scheduler every pass; taking and releasing the lock clear it, so a count
#           set for one matrix never carries into the next.  A matrix started with no
#           `--jobs` and given no `--set-jobs` re-reads the slot rule instead, each pass
#           a configuration ends and every MATRIX_SLOTS_EVERY seconds (`slots_beside`)

matrix_state_dir() {
  local d
  d=$(common_git_dir) || return 1
  mkdir -p "$d/vaelii-matrix" 2>/dev/null || return 1
  printf '%s/vaelii-matrix\n' "$d"
}

# box_state_dir prints the directory every clone on the box shares, creating it:
# VAELII_BOX_STATE_DIR, else `$XDG_STATE_HOME/vaelii`, else `~/.local/state/vaelii`.  The
# perf lock and the gate slots live there.  The matrix lock and its queue stay per clone,
# because a queued line names a commit of that clone.
box_state_dir() {
  local d="${VAELII_BOX_STATE_DIR:-${XDG_STATE_HOME:-$HOME/.local/state}/vaelii}"
  mkdir -p "$d" 2>/dev/null || return 1
  printf '%s\n' "$d"
}

# lock_create <lock file> <line> creates the lock file holding <line>, or returns 1 when the
# file exists.  noclobber opens it O_CREAT|O_EXCL, so of two takers only one creates it.
# Every take and restore goes through here rather than `ln`, which Android refuses: a
# lock file is created before its line is written, so an empty one is a take in progress.
lock_create() {
  ( set -o noclobber; printf '%s\n' "$2" >"$1" ) 2>/dev/null
}

# lock_break_stale <lock file> <line> removes the lock file when it still holds <line>, the
# stale lock read before.  An empty <line> is a take in progress, and is left alone until
# the file is a minute old, which outlasts any taker not killed between create and write.
# The rename to a name of this shell's own is atomic, so of two waiters breaking one stale
# lock only one moves it.  A file that no longer holds <line> is a lock taken since the
# read, and goes back through `lock_create`, which refuses to overwrite a lock taken in
# between.
lock_break_stale() {
  local held="$1.stale.$$"
  [[ -z "$2" && -n "$(find "$1" -maxdepth 0 -mmin -1 2>/dev/null)" ]] && return 0
  mv "$1" "$held" 2>/dev/null || return 0
  [[ "$(cat "$held" 2>/dev/null)" == "$2" ]] || lock_create "$1" "$(cat "$held")"
  rm -f "$held"
}

# The lock's line when a live matrix holds it, else nothing.  A lock whose pid is gone,
# or is no longer a test-matrix, is stale and is removed.
matrix_lock_holder() {
  local dir line pid
  dir=$(matrix_state_dir) || return 0
  line=$(cat "$dir/lock" 2>/dev/null) || return 0
  pid=${line%% *}
  if [[ -n "$pid" ]] && ps -o command= -p "$pid" 2>/dev/null | grep -q 'test-matrix'; then
    printf '%s\n' "$line"
  else
    lock_break_stale "$dir/lock" "$line"
  fi
}

# matrix_lock_take <revision> <run dir> takes the lock for this shell, or returns 1 while
# another matrix holds it.
matrix_lock_take() {
  local dir
  dir=$(matrix_state_dir) || return 0
  matrix_lock_holder >/dev/null
  lock_create "$dir/lock" "$$ $1 $(date '+%s') $2" || return 1
  rm -f "$dir/jobs"
}

matrix_lock_release() {
  local dir line
  dir=$(matrix_state_dir) || return 0
  line=$(cat "$dir/lock" 2>/dev/null) || return 0
  [[ "${line%% *}" == "$$" ]] && rm -f "$dir/lock" "$dir/jobs"
  return 0
}

# The file the running matrix re-reads its slot count from.  Its scheduler resolves the
# path once and reads it with the `read` builtin, so the one-second poll forks nothing.
matrix_jobs_file() {
  local dir
  dir=$(matrix_state_dir) || return 1
  printf '%s/jobs\n' "$dir"
}

# Who is asking for a matrix, as one word: the session id in EDIT_SESSION when the
# caller's environment sets one, else the login name.
matrix_requester() {
  if [[ -n "${EDIT_SESSION:-}" ]]; then
    printf 'session:%s\n' "$EDIT_SESSION"
  else
    printf 'user:%s\n' "${USER:-unknown}"
  fi
}

# matrix_queue_add <commit> <selector> <requester>
matrix_queue_add() {
  local dir
  dir=$(matrix_state_dir) || return 1
  printf '%s %s %s\n' "$1" "$2" "$3" >>"$dir/queue"
}

# Prints the queued requests (and empties the queue) as one `<commit> <selector>
# <requesters>`: the commit every queued baseline descends from, `:all` where the
# selectors differ, and the requesters comma-joined.  Prints nothing when the queue is
# empty.
matrix_queue_take() {
  local dir taken bases sels base sel who
  dir=$(matrix_state_dir) || return 0
  [[ -s "$dir/queue" ]] || return 0
  taken="$dir/queue.$$"
  mv "$dir/queue" "$taken" 2>/dev/null || return 0
  bases=$(cut -d' ' -f1 "$taken" | sort -u)
  sels=$(cut -d' ' -f2 "$taken" | sort -u)
  who=$(cut -d' ' -f3 "$taken" | grep -v '^$' | sort -u | paste -sd, -)
  rm -f "$taken"
  # word-split on purpose: one commit per word
  # shellcheck disable=SC2086
  if [[ $(printf '%s\n' "$bases" | wc -l) -gt 1 ]]; then
    base=$(git merge-base --octopus $bases 2>/dev/null) || base=$(printf '%s\n' "$bases" | head -1)
  else
    base=$bases
  fi
  if [[ $(printf '%s\n' "$sels" | wc -l) -gt 1 ]]; then sel=":all"; else sel=$sels; fi
  printf '%s %s %s\n' "$base" "$sel" "${who:-unknown}"
}

# ---- the configurations a yield stopped ---------------------------------------------------
#
# `yield-stopped` lists, one per line, the configurations an `--owed` run left without a
# verdict when it yielded to a queued request.  The next `--owed` run that owes one launches
# it first and does not yield before it has a verdict, so the slowest configuration is not
# stopped by every yield in turn.  Only the lock holder writes the file.

# matrix_yield_stopped_add <config>…
matrix_yield_stopped_add() {
  local dir
  dir=$(matrix_state_dir) || return 1
  (( $# > 0 )) || return 0
  printf '%s\n' "$@" >>"$dir/yield-stopped"
}

# The listed configurations, one per line, each once.
matrix_yield_stopped() {
  local dir
  dir=$(matrix_state_dir) || return 0
  [[ -s "$dir/yield-stopped" ]] || return 0
  sort -u "$dir/yield-stopped"
}

# matrix_yield_stopped_take <config>… removes those configurations from the list: the run
# holding the lock owes each of them a verdict now.
matrix_yield_stopped_take() {
  local dir rest
  dir=$(matrix_state_dir) || return 0
  [[ -s "$dir/yield-stopped" ]] || return 0
  rest="$dir/yield-stopped.$$"
  sort -u "$dir/yield-stopped" | grep -vxF -f <(printf '%s\n' "$@") >|"$rest"
  mv "$rest" "$dir/yield-stopped"
}

# ---- the cooldown after a red matrix ------------------------------------------------------
#
# A red matrix writes `red`: `<epoch> <run dir>`.  For MATRIX_RED_COOLDOWN seconds after
# it (1800 by default) a new matrix, started or queued, is refused, because a re-run that
# soon repeats the same failures.  A green matrix removes the file.

matrix_red_mark() {
  local dir
  dir=$(matrix_state_dir) || return 0
  printf '%s %s\n' "$(date '+%s')" "$1" >|"$dir/red"
}

matrix_red_clear() {
  local dir
  dir=$(matrix_state_dir) || return 0
  rm -f "$dir/red"
}

# The `red` line while the cooldown lasts, else nothing.
matrix_red_recent() {
  local dir line cool="${MATRIX_RED_COOLDOWN:-1800}"
  [[ "$cool" =~ ^[0-9]+$ ]] || cool=1800
  (( cool > 0 )) || return 0
  dir=$(matrix_state_dir) || return 0
  line=$(cat "$dir/red" 2>/dev/null) || return 0
  (( $(date '+%s') - ${line%% *} < cool )) && printf '%s\n' "$line"
  return 0
}

# ---- one perf run at a time, and a cap on concurrent sharded suites -----------------------
#
# `lein perf` and `lein perf-ab` time code, and a second perf run beside the first loads
# the cores both are timing: each reads the other's JVMs as its own regression.  The
# suites other sessions run beside them drop to one slot. So every perf run, `--only` and
# `lein gate`'s perf stage included, from any clone or worktree on the box, holds
# `perf-lock` in `box_state_dir` while it measures.
#
# `lein test-parallel` sizes its shard count from the vaelii JVMs already running
# (`suite_shards`, floored at `TEST_MIN_JOBS`), so seven suites started together would each
# start that floor's shards. So a sharded suite holds one of GATE_MAX_CONCURRENT gate slots
# (2 by default, `0` for no cap), `gate-lock.1` … `gate-lock.<n>` in `box_state_dir`, shared
# by every clone and worktree on the box. `lein gate` takes its slot for its test stage alone
# and exports GATE_SLOT, so the `lein test-parallel` it runs takes none of its own; a
# `lein test-parallel` run outside `lein gate` takes one for its whole run. The shards start after
# the take, so their count reads the box as it is at admission. Lint runs while `lein gate`
# waits, and `lein gate` releases its slot before its perf stage takes `perf-lock`, so no
# process holds both.
#
# A run that finds every slot of its lock held waits, naming the holders once a minute;
# `PERF_NO_WAIT=1` and `GATE_NO_WAIT=1` exit 75 instead.
#
#   perf-lock, gate-lock.<i>  `<pid> <revision> <epoch> <requester> <command…> (in <checkout>)`
#                             of the holder

# lock_holder <lock file> <command regex> prints the lock's line when its pid is alive and
# that pid's command matches the regex, else nothing. A lock whose pid is gone, or runs
# another command, is stale and is removed.
lock_holder() {
  local line pid
  line=$(cat "$1" 2>/dev/null) || return 0
  pid=${line%% *}
  if [[ -n "$pid" ]] && ps -o command= -p "$pid" 2>/dev/null | grep -qE "$2"; then
    printf '%s\n' "$line"
  else
    lock_break_stale "$1" "$line"
  fi
}

# lock_duration <seconds> prints `4m12s`, or `12s` under a minute.
lock_duration() {
  if (( $1 >= 60 )); then printf '%dm%02ds\n' $(($1 / 60)) $(($1 % 60)); else printf '%ds\n' "$1"; fi
}

# lock_pad <text> <cells> [r] pads <text> to <cells> characters on the right, or on the
# left when the third argument is `r`, for a numeric column.
lock_pad() {
  local s="$1" n="$2" pad
  (( ${#s} >= n )) && { printf '%s' "$s"; return; }
  pad=$(printf '%*s' $(( n - ${#s} )) "")
  if [[ "${3:-}" == r ]]; then printf '%s%s' "$pad" "$s"; else printf '%s%s' "$s" "$pad"; fi
}

# lock_rows reads lock lines and prints them as an aligned block, one row each: the age it
# has been held, its pid, revision, requester and command.  A session id is cut to eight
# characters.  The age takes the warning colour, the pid, revision and requester the muted
# one, the command the ink; the caller's ui.sh names them, and an unset colour is empty.
lock_rows() {
  local line pid rev epoch who cmd kind id a w row
  local lrows=() wa=0 wp=0 wr=0 ww=0
  while IFS= read -r line; do
    [[ -n "$line" ]] || continue
    read -r pid rev epoch who cmd <<<"$line"
    [[ "$epoch" =~ ^[0-9]+$ ]] || epoch=$(date '+%s')
    a=$(lock_duration $(( $(date '+%s') - epoch )))
    kind=${who%%:*}; id=${who#*:}
    (( ${#id} > 8 )) && id=${id:0:8}
    w="$kind:$id"
    lrows+=("$a"$'\t'"$pid"$'\t'"$rev"$'\t'"$w"$'\t'"$cmd")
    (( ${#a} > wa )) && wa=${#a}; (( ${#pid} > wp )) && wp=${#pid}
    (( ${#rev} > wr )) && wr=${#rev}; (( ${#w} > ww )) && ww=${#w}
  done
  (( ${#lrows[@]} == 0 )) && return 0
  for row in "${lrows[@]}"; do
    IFS=$'\t' read -r a pid rev w cmd <<<"$row"
    printf '  %s%s%s %s%s%s %s%s%s %s%s%s  %s\n' \
      "${U_WARN:-}"  "$(lock_pad "$a" "$wa" r)"   "${U_OFF:-}" \
      "${U_MUTED:-}" "$(lock_pad "$pid" "$wp" r)" "${U_OFF:-}" \
      "${U_MUTED:-}" "$(lock_pad "$rev" "$wr")" "${U_OFF:-}" \
      "${U_INK:-}"   "$(lock_pad "$w" "$ww")"   "${U_OFF:-}" "$cmd"
  done
}

# slot_pause <seconds> sleeps so a trapped INT or TERM runs at once.  Job control is off
# for the sleep, because a background job under the caller's `set -m` calls setpgid, which
# the session sandbox refuses and bash reports as `child setpgid …: Operation not permitted`
# on every wait.
slot_pause() {
  local had=0
  [[ $- == *m* ]] && { had=1; set +m; }
  sleep "$1" & wait $! 2>/dev/null
  (( had )) && set -m
}

# lock_take <dir fn> <name> <slots> <command regex> <no-wait variable> <noun> <command…>
# takes one slot of a lock for this shell, in the directory <dir fn> prints.  The file is
# `<name>` when <slots> is 1, else the first free of `<name>.1` … `<name>.<slots>`. It
# sets LOCK_FILE to the file taken and LOCK_WAITED to the seconds it waited. While every
# slot is held it waits, naming the holders once a minute, or returns 75 when the variable
# named <no-wait variable> is non-empty. Each attempt is one `lock_create` per slot.
lock_take() {
  local dirfn="$1" name="$2" n="$3" re="$4" nowait="$5" noun="$6"; shift 6
  local dir line f i held state waited=0 files=()
  LOCK_FILE=''; LOCK_WAITED=0
  dir=$("$dirfn") || return 0
  if (( n == 1 )); then files=("$dir/$name"); state="the $noun is held"; else
    for ((i = 1; i <= n; i++)); do files+=("$dir/$name.$i"); done
    state="all $n ${noun}s are held"
  fi
  local top; top=$(git rev-parse --show-toplevel 2>/dev/null) || top=$PWD
  while :; do
    line="$$ $(git rev-parse --short HEAD 2>/dev/null) $(date '+%s') $(matrix_requester) $* (in ${top/#"$HOME"/\~})"
    for f in "${files[@]}"; do
      lock_holder "$f" "$re" >/dev/null
      if lock_create "$f" "$line"; then
        LOCK_FILE=$f; LOCK_WAITED=$waited
        return 0
      fi
    done
    held=$(for f in "${files[@]}"; do lock_holder "$f" "$re"; done)
    if [[ -n "$held" ]]; then
      if [[ -n "${!nowait:-}" ]]; then
        printf '  %s%s%s\n' "${U_WARN:-}" "$state" "${U_OFF:-}" >&2
        printf '%s\n' "$held" | lock_rows >&2
        printf '  %s is set, so this exits 75; unset it to wait (scripts/lib/slots.sh).\n' "$nowait" >&2
        return 75
      fi
      if (( waited % 60 == 0 )); then
        printf '  %swaiting%s — %s · %s so far\n' \
          "${U_WARN:-}" "${U_OFF:-}" "$state" "$(lock_duration "$waited")" >&2
        printf '%s\n' "$held" | lock_rows >&2
      fi
    fi
    slot_pause 5
    waited=$((waited + 5))
  done
}

# lock_release <lock file> removes the file when this shell's pid holds it.
lock_release() {
  local line
  [[ -n "$1" ]] || return 0
  line=$(cat "$1" 2>/dev/null) || return 0
  [[ "${line%% *}" == "$$" ]] && rm -f "$1"
  return 0
}

# perf_lock_take <command…> takes the perf lock for this shell, waiting while another perf
# run holds it (or exiting 75 under PERF_NO_WAIT=1), and releases it when the shell exits.
# A holder that is no longer perf.sh or perf-ab.sh is stale.
perf_lock_take() {
  lock_take box_state_dir perf-lock 1 'perf(-ab)?\.sh' PERF_NO_WAIT 'perf lock' "$@" || exit $?
  [[ -n "$LOCK_FILE" ]] && trap perf_lock_release EXIT
  return 0
}

perf_lock_release() {
  local dir
  dir=$(box_state_dir) || return 0
  lock_release "$dir/perf-lock"
}

# gate_slot_take <command…> takes a gate slot for this shell and sets GATE_SLOT to its file
# and GATE_SLOT_WAITED to the seconds waited; returns 75 under GATE_NO_WAIT=1 when none is
# free. GATE_MAX_CONCURRENT=0 takes nothing. A holder that is no longer gate.sh or
# test-parallel.sh is stale. The caller releases with gate_slot_release, on its EXIT trap too.
gate_slot_take() {
  local n="${GATE_MAX_CONCURRENT:-2}" rc=0
  [[ "$n" =~ ^[0-9]+$ ]] || n=2
  GATE_SLOT=''; GATE_SLOT_WAITED=0
  (( n > 0 )) || return 0
  lock_take box_state_dir gate-lock "$n" 'gate\.sh|test-parallel\.sh' GATE_NO_WAIT 'gate slot' "$@" || rc=$?
  GATE_SLOT=$LOCK_FILE
  # shellcheck disable=SC2034  # gate.sh reads it
  GATE_SLOT_WAITED=$LOCK_WAITED
  return "$rc"
}

gate_slot_release() {
  lock_release "${GATE_SLOT:-}"
  GATE_SLOT=''
}

# ---- one memory read at a time ------------------------------------------------------------
#
# The memory term charges the vaelii JVMs running when it reads.  Two suites that read it
# before either one's JVMs start each count the same free memory: on 2026-11-29 two
# `lein gate` runs started 2 s apart and ran 62 test JVMs between them.  So
# `lein test-parallel`, and `lein test-matrix` before each batch of launches, holds
# `mem-admit` in `box_state_dir` from its read of the term until a JVM runs below each
# process it started, or MEMORY_SETTLE_MAX seconds pass, and the next read charges those
# JVMs.
#
#   mem-admit  `<pid> <revision> <epoch> <requester> <command…> (in <checkout>)` of the holder

# The longest a run holds `mem-admit` while its JVMs start, in seconds.  Read from the
# environment so a caller whose `lein` starts no JVM (`matrix_queue_test`'s stand-in) waits
# a short hold instead of the full one for a JVM that never appears.
MEMORY_SETTLE_MAX="${MEMORY_SETTLE_MAX:-180}"

# A holder of `mem-admit` that runs neither script is stale.
MEMORY_ADMIT_HOLDERS='test-parallel\.sh|test-matrix\.sh'

# memory_admit_take <command…> takes `mem-admit` for this shell, waiting while another run
# holds it, or returns 75 under GATE_NO_WAIT=1.
memory_admit_take() {
  lock_take box_state_dir mem-admit 1 "$MEMORY_ADMIT_HOLDERS" GATE_NO_WAIT 'memory admission lock' "$@" || return $?
  MEM_ADMIT=$LOCK_FILE
}

# memory_admit_try <command…> takes `mem-admit` for this shell when no live run holds it,
# and returns 1 at once when one does.  The matrix's scheduler calls it once a pass, so
# a wait does not stop it reaping the configurations that end.
memory_admit_try() {
  local f top
  MEM_ADMIT=''
  # no state directory takes no lock, as `lock_take` does
  f=$(box_state_dir) || return 0
  f="$f/mem-admit"
  top=$(git rev-parse --show-toplevel 2>/dev/null) || top=$PWD
  lock_holder "$f" "$MEMORY_ADMIT_HOLDERS" >/dev/null
  lock_create "$f" "$$ $(git rev-parse --short HEAD 2>/dev/null) $(date '+%s') $(matrix_requester) $* (in ${top/#"$HOME"/\~})" \
    || return 1
  MEM_ADMIT=$f
}

memory_admit_release() {
  lock_release "${MEM_ADMIT:-}"
  MEM_ADMIT=''
}

# vaelii_jvms_below <pid…> prints how many vaelii JVMs run below any of the pids, leaving
# out the leiningen launchers as `running_vaelii_jvms` does.  The executable must be `java`,
# so the awk reading the table does not count itself.
vaelii_jvms_below() {
  ps -A -o pid=,ppid=,command= | awk -v roots="$*" '
    BEGIN { split(roots, r, " "); for (i in r) root[r[i]] = 1 }
    { up[$1] = $2
      if ($3 ~ /(^|\/)java$/ && $0 ~ /vaelii/ && $0 !~ /leiningen\.core\.main/) jvm[$1] = 1 }
    END { n = 0
          for (p in jvm) { q = up[p]; while (q > 1 && !(q in root)) q = up[q]; if (q in root) n++ }
          print n }'
}

# memory_admit_settle <pid…> releases `mem-admit` once the vaelii JVMs below the given pids
# number at least those pids still alive, or after MEMORY_SETTLE_MAX seconds.
memory_admit_settle() {
  local waited=0 live p
  while (( waited < MEMORY_SETTLE_MAX )); do
    live=0
    for p in "$@"; do kill -0 "$p" 2>/dev/null && live=$((live + 1)); done
    (( live == 0 )) && break
    (( $(vaelii_jvms_below "$@") >= live )) && break
    slot_pause 2
    waited=$((waited + 2))
  done
  memory_admit_release
}
