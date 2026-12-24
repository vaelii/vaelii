#!/usr/bin/env bash
# scripts/lib/perf-report.sh — the live frame of a `lein perf` run and its closing
# summary, both read off the run's log.  `scripts/perf.sh` draws it on a terminal and `lein gate`'s perf
# stage draws it under its own banner; both read the same markers.
#
# `vaelii.bench.perf` prints its markers on stderr, which both callers merge into the log:
#   perf-plan <total> <jobs> <name>…                      the checks, once
#   perf-start <name> <worker> <epoch-s>                  a worker took a check
#   perf-progress k/total <name> <status> <ratio> <bound> <secs>
#   perf-retry    k/total …                               the same, for the re-run of a
#                                                         check over its bound
# The harness prints `-` for a check with no bound.
# and its report on stdout once every check has a verdict.
#
# Before the harness starts, `scripts/perf.sh`'s lock wait lands in the same stream
# (`waiting — the perf lock is held · <time> so far` and a holder row, scripts/lib/slots.sh),
# and the frame paints that instead of the harness rows until the harness prints its banner.
#
# The frame's estimate of the time left is the previous runs' seconds for each check not
# finished (`PERF_TIMINGS`, written by `perf_timings_save`), over the worker count.  A
# check no run has timed counts as the mean of this run's finished checks.
#
# Sourced after scripts/lib/ui.sh, never executed.
# shellcheck disable=SC2034

PERF_TIMINGS=logs/perf/timings.tsv

# perf_scan <log> prints the log's state as tab-separated records, one awk pass:
#   L  held-age requester command             the perf lock's holder, while the run waits
#   P  total jobs done fails retry-done retry-total eta-secs ok unmet noise baseline
#   B  the harness banner's counts            `6 check(s), tolerance 1.00x, …`
#   W  worker name seconds-running            one per worker holding a check
#   F  status name ratio bound marker         a check whose newest verdict is fail, at the top
#   D  status name ratio bound marker         the six newest of the other checks, oldest first
perf_scan() {
  local now
  now=$(date +%s)
  awk -v now="$now" -F'\t' '
    FNR == NR && FILENAME != "-" && NF >= 2 { prior[$1] = $2; next }
    {
      n = split($0, f, " ")
      if ($0 ~ /^vaelii performance checks — /) {
        banner = substr($0, index($0, "— ") + 4); lwait = 0; lwho = ""
      }
      else if (f[1] == "waiting" && $0 ~ /perf lock is held/) { lwait = 1; lwho = "" }
      else if (lwait && lwho == "" && f[1] ~ /^[0-9]/ && f[2] ~ /^[0-9]+$/) {
        lage = f[1]; lwho = f[4]; lcmd = f[5]
        for (i = 6; i <= n; i++) lcmd = lcmd " " f[i]
      }
      else if (f[1] == "perf-plan") {
        total = f[2]; jobs = f[3]
        for (i = 4; i <= n; i++) plan[f[i]] = 1
      } else if (f[1] == "perf-start") {
        cur[f[3]] = f[2]; at[f[3]] = f[4]; started[f[2]] = 1
      } else if (f[1] == "perf-progress" || f[1] == "perf-retry") {
        split(f[2], kt, "/")
        if (f[1] == "perf-progress") { done = kt[1]; if (!total) total = kt[2] }
        else { rdone = kt[1]; rtotal = kt[2] }
        for (w in cur) if (cur[w] == f[3]) delete cur[w]
        st = f[4]
        if (f[1] == "perf-progress") {
          fin[f[3]] = 1; secs[f[3]] = f[7]; sum += f[7]; nsum++
          if (st == "fail") fails++; else if (st == "pass") ok++
          else if (st == "unmet") unmet++; else if (st == "noise") noise++
          else if (st == "baseline") base++
        }
        last[++nl] = st "\t" f[3] "\t" f[5] "\t" f[6] "\t" f[1]
        lstatus[f[3]] = st; lrec[f[3]] = last[nl]
      }
    }
    END {
      mean = nsum ? sum / nsum : 0
      left = 0; known = 0
      for (c in plan) {
        if (c in fin) continue
        p = (c in prior) ? prior[c] : mean
        if (c in prior) known++
        for (w in cur) if (cur[w] == c) { p -= now - at[w]; if (p < 5) p = 5 }
        left += p
      }
      if (!jobs) jobs = 1
      eta = (known || nsum >= 3) ? int(left / jobs) : -1
      if (lwho != "") printf "L\t%s\t%s\t%s\n", lage, lwho, lcmd
      printf "P\t%d\t%d\t%d\t%d\t%d\t%d\t%d\t%d\t%d\t%d\t%d\n", total, jobs, done, fails, \
             rdone, rtotal, eta, ok, unmet, noise, base
      if (banner != "") printf "B\t%s\n", banner
      for (w = 1; w <= jobs; w++) if (w in cur) printf "W\t%d\t%s\t%d\n", w, cur[w], now - at[w]
      # a check whose newest verdict is fail stays at the top of the frame, so it does
      # not leave with the six newest; the rows are sorted by name, a content order
      np = 0
      for (c in lstatus) if (lstatus[c] == "fail") fname[++np] = c
      for (i = 2; i <= np; i++) {
        v = fname[i]; j = i - 1
        while (j >= 1 && fname[j] > v) { fname[j + 1] = fname[j]; j-- }
        fname[j + 1] = v
      }
      for (i = 1; i <= np; i++) printf "F\t%s\n", lrec[fname[i]]
      # the six newest verdicts of the checks that are not in that set, oldest first
      shown = 0
      for (i = nl; i >= 1 && shown < 6; i--) {
        split(last[i], lf, "\t")
        if (lstatus[lf[2]] == "fail") continue
        buf[++shown] = last[i]
      }
      for (i = shown; i >= 1; i--) printf "D\t%s\n", buf[i]
    }
  ' "$(test -r "$PERF_TIMINGS" && echo "$PERF_TIMINGS" || echo /dev/null)" "$1" 2>/dev/null
}

# perf_mark <status> prints a verdict's glyph in its colour.
perf_mark() {
  case "$1" in
    pass)     printf '%s✓%s' "$U_OK" "$U_OFF" ;;
    fail)     printf '%s✗%s' "$U_ERR" "$U_OFF" ;;
    unmet)    printf '%s!%s' "$U_WARN" "$U_OFF" ;;
    *)        printf '%s·%s' "$U_MUTED" "$U_OFF" ;;
  esac
}

# perf_gauge <ratio> <bound> <cells> prints `1.12x ━━━━━━━╾───  75% of 1.50x`: the growth
# as a share of its bound, coloured as the statusline colours a fill.
perf_gauge() {
  local ratio="$1" bound="$2" w="$3" pct col
  case "$bound" in
    -|"")  printf '%s%6sx%s  %sno bound%s' "$U_TITLE" "$ratio" "$U_OFF" "$U_MUTED" "$U_OFF"; return ;;
    noise) printf '%s%6sx%s  %sbelow the noise floor, not judged%s' "$U_TITLE" "$ratio" "$U_OFF" \
             "$U_MUTED" "$U_OFF"; return ;;
  esac
  pct=$(awk -v r="$ratio" -v b="$bound" 'BEGIN { printf "%d", (b > 0 ? 100 * r / b : 0) }')
  col=$(ui_pct_sgr "$pct")
  printf '%s%6sx%s %s %s%4s%%%s %sof %sx%s' "$U_TITLE" "$ratio" "$U_OFF" \
    "$(ui_bar "$(( pct > 100 ? 100 : pct ))" 100 "$w" "$col")" "$col" "$pct" "$U_OFF" \
    "$U_MUTED" "$bound" "$U_OFF"
}

# perf_frame <log> <t0-seconds> [<indent>] paints the live frame through `ui_paint`.
PERF_TICK=0
perf_frame() {
  local log="$1" t0="$2" ind="${3:-   }" total=0 jobs=1 done=0 fails=0 rdone=0 rtotal=0
  local eta=-1 ok=0 unmet=0 noise=0 base=0 namew bw sfx pct fill banner=""
  local lage="" lwho="" lcmd=""
  local -a rec=() workers=() failing=() recent=()
  while IFS=$'\t' read -r -a rec; do
    case "${rec[0]:-}" in
      L) lage=${rec[1]}; lwho=${rec[2]}; lcmd=${rec[3]} ;;
      P) total=${rec[1]}; jobs=${rec[2]}; done=${rec[3]}; fails=${rec[4]}; rdone=${rec[5]}
         rtotal=${rec[6]}; eta=${rec[7]}; ok=${rec[8]}; unmet=${rec[9]}; noise=${rec[10]}
         base=${rec[11]} ;;
      B) banner="${rec[1]}" ;;
      W) workers+=("${rec[1]}"$'\t'"${rec[2]}"$'\t'"${rec[3]}") ;;
      F) failing+=("${rec[1]}"$'\t'"${rec[2]}"$'\t'"${rec[3]}"$'\t'"${rec[4]}"$'\t'"${rec[5]}") ;;
      D) recent+=("${rec[1]}"$'\t'"${rec[2]}"$'\t'"${rec[3]}"$'\t'"${rec[4]}"$'\t'"${rec[5]}") ;;
    esac
  done < <(perf_scan "$log")
  PERF_TICK=$((PERF_TICK + 1))
  namew=$(( COLS - ${#ind} - 44 )); (( namew > 44 )) && namew=44; (( namew < 16 )) && namew=16

  if (( total == 0 )); then
    if [[ -n "$lwho" ]]; then
      ui_paint "$ind$U_ACC${UI_SPIN[PERF_TICK % 10]}$U_OFF ${U_WARN}waiting for the perf lock$U_OFF${U_MUTED} · $(ui_dur $((SECONDS - t0))) so far$U_OFF"
      ui_paint "$ind  ${U_MUTED}held for $lage by${U_OFF} $U_INK$lcmd$U_OFF${U_MUTED} · $lwho$U_OFF"
      ui_paint "$ind  ${U_MUTED}this run starts when the lock is released$U_OFF"
    else
      ui_paint "$ind$U_ACC${UI_SPIN[PERF_TICK % 10]}$U_OFF ${U_MUTED}starting the harness · $(ui_dur $((SECONDS - t0)))$U_OFF"
    fi
    return 0
  fi
  [[ -n "$banner" ]] && ui_paint "$ind$(ui_nums "$banner")"
  pct=$(( done * 100 / total ))
  sfx="$done/$total · $pct% · $(ui_dur $((SECONDS - t0)))"
  (( eta >= 0 && done < total )) && sfx="$sfx · ~$(ui_dur "$eta") left"
  (( rtotal > 0 || (done == total && fails > 0) )) \
    && sfx="$sfx · re-running $rdone/$(( rtotal > 0 ? rtotal : fails )) over the bound"
  bw=$(( COLS - ${#ind} - ${#sfx} - 3 )); (( bw > 60 )) && bw=60; (( bw < 10 )) && bw=10
  fill="$U_ACC"; (( fails > 0 )) && fill="$U_ERR"
  ui_paint "$ind$(ui_bar "$done" "$total" "$bw" "$fill")  $(ui_nums "$sfx")"

  local row w name secs st ratio bound marker note nw
  # A verdict row holds the mark's 6 columns, the name, the gauge's 35 and a note of up to
  # 23, so its name column is narrower than a worker row's.
  nw=$(( COLS - 1 - ${#ind} - 64 )); (( nw > namew )) && nw=$namew; (( nw < 12 )) && nw=12
  # The summary row is painted last, so a frame the terminal cuts at UI_MAX would lose it
  # first.  The recent verdicts take only the rows left after the workers, the failing
  # checks and the three fixed rows: the gauge, the summary and the banner when it exists.
  local slots=$(( UI_MAX - 2 - ${#workers[@]} - ${#failing[@]} )) rmax shown=()
  [[ -n "$banner" ]] && slots=$(( slots - 1 ))
  rmax=${#recent[@]}
  (( rmax > 6 )) && rmax=6
  (( slots < rmax )) && rmax=$slots
  (( rmax > 0 )) && shown=("${recent[@]:${#recent[@]}-rmax:rmax}")
  for row in ${workers[@]+"${workers[@]}"}; do
    IFS=$'\t' read -r w name secs <<<"$row"
    ui_paint "$(printf '%s%sw%s%s %s%s%s %s %s%6s%s' "$ind" "$U_MUTED" "$w" "$U_OFF" "$U_ACC" \
      "${UI_SPIN[(PERF_TICK + w) % 10]}" "$U_OFF" "$(ui_pad "$(ui_clip "$name" "$namew")" "$namew")" \
      "$U_MUTED" "$(ui_dur "$secs")" "$U_OFF")"
  done
  # A check whose newest verdict is fail is drawn above the six newest, so the failure
  # stays in the frame while later checks finish.
  for row in ${failing[@]+"${failing[@]}"} ${shown[@]+"${shown[@]}"}; do
    IFS=$'\t' read -r st name ratio bound marker <<<"$row"
    note=""
    [[ "$st" == fail && "$marker" == perf-progress ]] && note="  runs again at the end"
    [[ "$marker" == perf-retry ]] && note="  the re-run"
    [[ "$st" == noise ]] && bound=noise
    ui_paint "$(printf '%s   %s %s %s%s%s%s' "$ind" "$(perf_mark "$st")" \
      "$(ui_pad "$(ui_clip "$name" "$nw")" "$nw")" "$(perf_gauge "$ratio" "$bound" 12)" \
      "$U_MUTED" "$note" "$U_OFF")"
  done
  ui_paint "$ind$(ui_nums "$ok ok · $fails over the bound · $unmet unmet · $noise noise · $base baseline")"
}

# perf_digest <log> [<indent>] [failures] prints the closing summary.  Each check over its
# bound or unmet shows its claim and readings, and the five passing checks nearest their
# bound show as gauges.  The settle-hour table follows when the run printed one.  With
# `failures` only the checks over their bound show, which is what a failed `lein gate`
# perf stage prints.  The run's report lists every check in plan order, so a tail of the
# log ends on whichever checks were planned last.  The full report stays in the log.
perf_digest() {
  local log="$1" ind="${2:-  }" mode="${3:-}" st name ratio bound line tmp
  tmp=$(mktemp -t vaelii-perf-digest.XXXXXX) || return 0
  # report blocks: `  <name>  <STATUS…>`, then four-space lines; the growth line carries
  # the ratio and the bound
  awk '
    /^  [a-z][a-z0-9-]+ +(PASS|FAIL|UNMET|noise|baseline)/ {
      if (name != "") emit()
      name = $1; st = $2; body = ""; ratio = ""; bound = ""; next }
    name != "" && /^    / {
      body = body $0 "\n"
      if (match($0, /growth [0-9.]+x/)) ratio = substr($0, RSTART + 7, RLENGTH - 8)
      if (match($0, /bound [0-9.]+x/))  bound = substr($0, RSTART + 6, RLENGTH - 7)
      next }
    name != "" && /^$/ { emit(); name = "" }
    function emit() { printf "%s\t%s\t%s\t%s\t%s\n", st, name, ratio, (bound == "" ? "-" : bound), body_esc(body) }
    function body_esc(b) { gsub(/\n/, "\\n", b); return b }
    END { if (name != "") emit() }
  ' "$log" >"$tmp"
  # over the bound, and unmet: the whole block.  `failures` leaves unmet out: an unmet
  # check is over its bound and did not fail the run.
  while IFS=$'\t' read -r st name ratio bound line; do
    if [[ "$mode" == failures ]]; then
      [[ "$st" == FAIL ]] || continue
    else
      case "$st" in FAIL|UNMET) ;; *) continue ;; esac
    fi
    printf '%s%s  %s%s%s  %s\n' "$ind" "$(perf_mark "$(printf '%s' "$st" | tr '[:upper:]' '[:lower:]')")" \
      "$U_BOLD" "$(ui_pad "$(ui_clip "$name" 40)" 40)" "$U_OFF" "$(perf_gauge "$ratio" "$bound" 12)"
    printf '%b' "$line" | sed "s/^    /$ind    /"
  done <"$tmp"
  if [[ "$mode" == failures ]]; then
    command rm -f "$tmp"
    return 0
  fi
  # the five passing checks nearest their bound
  awk -F'\t' '$1 == "PASS" && $4 != "-" && $4 > 0 { printf "%.4f\t%s\t%s\t%s\n", $3 / $4, $2, $3, $4 }' \
      "$tmp" | sort -rn | head -5 >"$tmp.near"
  if [[ -s "$tmp.near" ]]; then
    printf '%s%snearest their bound%s\n' "$ind" "$U_MUTED" "$U_OFF"
    while IFS=$'\t' read -r _ name ratio bound; do
      printf '%s%s  %s  %s\n' "$ind" "$(perf_mark pass)" "$(ui_pad "$(ui_clip "$name" 40)" 40)" \
        "$(perf_gauge "$ratio" "$bound" 12)"
    done <"$tmp.near"
  fi
  # the settle-hour table, verbatim, when the run printed one
  awk '/^the settle-hour settle/ { on = 1 } on && /^$/ { exit } on' "$log" | sed "s/^/$ind/"
  command rm -f "$tmp" "$tmp.near"
}

# perf_verdict <log> prints the harness's closing line, `N check(s) ok…` or `N of M checks
# REGRESSED: …`, coloured by which it is; nothing when the run printed none.
perf_verdict() {
  local v
  v=$(ui_strip "$1" | grep -E '^[0-9]+ (check\(s\) ok|of [0-9]+ checks REGRESSED)' | tail -1)
  [[ -n "$v" ]] || return 0
  if [[ "$v" == *REGRESSED* ]]; then printf '%s%s%s\n' "$U_BOLD$U_ERR" "$v" "$U_OFF"
  else printf '%s%s%s\n' "$U_BOLD$U_OK" "$v" "$U_OFF"; fi
}

# perf_timings_save <log> folds the run's per-check seconds into PERF_TIMINGS, newest
# winning, for the next frame's estimate.  A check's main-pass seconds are its figure; a
# re-run's are not, since a re-run measures a check the box slowed.
perf_timings_save() {
  local log="$1" tmp="$PERF_TIMINGS.$$"
  mkdir -p "$(dirname "$PERF_TIMINGS")" 2>/dev/null || return 0
  { [[ -r "$PERF_TIMINGS" ]] && cat "$PERF_TIMINGS"
    awk '$1 == "perf-progress" && NF >= 7 { printf "%s\t%s\n", $3, $7 }' "$log"
  } | awk -F'\t' 'NF == 2 { s[$1] = $2 } END { for (k in s) printf "%s\t%s\n", k, s[k] }' \
    | sort >"$tmp" && mv "$tmp" "$PERF_TIMINGS"
}
