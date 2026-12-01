#!/usr/bin/env bash
# scripts/lib/ui.sh — the terminal form of the vaelii identity, for every runner that
# prints a report: `lein lint`, `lein gate`, `lein perf` and `lein test-matrix`.
#
# vaelii.com and the browser (resources/public/vaelii.css) draw from one palette: the
# violet accent, the nine-step spectrum from red to pink, green for a believed sentex and
# the error red.  This file holds those values for a terminal, and four shapes built on
# them:
#
#   ui_rule   the browser's framed-region title, set into a rule with the region's
#             counts at the right:  ── lint ─────────────────── 14 checks · 3 lanes ──
#   ui_bar    the statusline's gauge: ━━━━━━━━╾────── filled in a colour, the rest in
#             the edge colour; the rainbow palette fills it with the spectrum, as the
#             logo's rung is drawn
#   ui_dur    a compact duration: 9s, 4m12s, 1h03m
#   ui_frame_start / ui_paint / ui_frame_end
#             a block of lines repainted in place, one paint a tick
#
# Sourced, never executed.  `ui_init <0|1>` sets the colour names, all empty with colour
# off, so a log written without a terminal holds no escape bytes.
#
#   VAELII_COLOR    always | never; unset asks the terminal (`ui_color_wanted`)
#   VAELII_THEME    dark | light, the terminal's ground; unset is dark
#   VAELII_PALETTE  violet | red | green | rainbow, the browser's palette dot; unset is violet
#
# A colour is 24-bit when COLORTERM is `truecolor` or `24bit`, else the nearest
# xterm-256 index.  Every name below is read by the sourcing script.
# shellcheck disable=SC2034

# ui_color_wanted <tty 0|1> exits 0 when colour is on.  VAELII_COLOR decides when set;
# otherwise NO_COLOR and CI turn it off, and <tty> decides.  A script `lein` runs has its
# stdout piped, so its alias passes `--tty` or `--no-tty` from leiningen's
# `System/console`, and the script hands that here; a log stays free of escapes.
ui_color_wanted() {
  case "$(printf '%s' "${VAELII_COLOR:-}" | tr '[:upper:]' '[:lower:]')" in
    always) return 0 ;;
    never)  return 1 ;;
  esac
  [[ -z "${NO_COLOR:-}" && -z "${CI:-}" ]] || return 1
  [[ "$1" == 1 && "${TERM:-}" != dumb ]]
}

# ui_sgr <rrggbb> <xterm-256 index> prints the foreground escape for one colour.
ui_sgr() {
  if (( UI_TRUECOLOR )); then
    printf '\033[38;2;%d;%d;%dm' "0x${1:0:2}" "0x${1:2:2}" "0x${1:4:2}"
  else
    printf '\033[38;5;%dm' "$2"
  fi
}

# ui_init <on 0|1> sets U_* (the roles) and U_RB (the spectrum, nine entries).  The
# values are vaelii.css's: dark from `:root`, light from `[data-theme="light"]`.
ui_init() {
  U_OFF=""; U_BOLD=""; U_TITLE=""; U_INK=""; U_MUTED=""; U_EDGE=""
  U_OK=""; U_WARN=""; U_ERR=""; U_INFO=""; U_ACC=""; U_ACC2=""; U_ACCB=""
  U_RB=("" "" "" "" "" "" "" "" "")
  UI_ON=0; UI_RAINBOW=0
  case "${VAELII_PALETTE:-violet}" in rainbow) UI_RAINBOW=1 ;; esac
  [[ "${1:-0}" == 1 ]] || return 0
  UI_ON=1
  case "${COLORTERM:-}" in truecolor|24bit) UI_TRUECOLOR=1 ;; *) UI_TRUECOLOR=0 ;; esac
  U_OFF=$'\033[0m'; U_BOLD=$'\033[1m'
  local acc
  if [[ "${VAELII_THEME:-dark}" == light ]]; then
    U_TITLE=$(ui_sgr 14151a 233); U_INK=$(ui_sgr 2b2d33 236); U_MUTED=$(ui_sgr 7a7f8c 244)
    U_EDGE=$(ui_sgr c9c9bf 251);  U_OK=$(ui_sgr 6da72f 70);    U_WARN=$(ui_sgr d69900 172)
    U_ERR=$(ui_sgr c0392b 130);   U_INFO=$(ui_sgr 1661c0 25)
    case "${VAELII_PALETTE:-violet}" in
      red)   acc="b91c1c 124 991b1b 88 0e7490 30" ;;
      green) acc="15803d 29 166534 23 b45309 130" ;;
      *)     acc="6d28d9 56 5b21b6 55 0f766e 29" ;;
    esac
    U_RB=("$(ui_sgr c21527 124)" "$(ui_sgr d32704 160)" "$(ui_sgr d69900 172)"
          "$(ui_sgr 6da72f 70)"  "$(ui_sgr 2daa8a 36)"  "$(ui_sgr 1893be 31)"
          "$(ui_sgr 1661c0 25)"  "$(ui_sgr 4b20b6 55)"  "$(ui_sgr b91d75 126)")
  else
    U_TITLE=$(ui_sgr e7e9f0 255); U_INK=$(ui_sgr c7cad3 252); U_MUTED=$(ui_sgr 848ba3 103)
    U_EDGE=$(ui_sgr 454b5e 239);  U_OK=$(ui_sgr a0d468 149);  U_WARN=$(ui_sgr ffce54 221)
    U_ERR=$(ui_sgr e06c6c 167);   U_INFO=$(ui_sgr 5d9cec 75)
    case "${VAELII_PALETTE:-violet}" in
      red)   acc="e06c6c 167 f0a0a0 217 67e8f9 81" ;;
      green) acc="7ec87e 114 a6dfa6 151 e0a566 179" ;;
      *)     acc="a78bfa 141 c4b5fd 183 5eead4 80" ;;
    esac
    U_RB=("$(ui_sgr ed5565 203)" "$(ui_sgr fc6e51 203)" "$(ui_sgr ffce54 221)"
          "$(ui_sgr a0d468 149)" "$(ui_sgr 48cfad 79)"  "$(ui_sgr 4fc1e9 74)"
          "$(ui_sgr 5d9cec 75)"  "$(ui_sgr ac92ec 141)" "$(ui_sgr ec87c0 211)")
  fi
  # shellcheck disable=SC2086  # the six words are three hex/index pairs
  set -- $acc
  U_ACC=$(ui_sgr "$1" "$2"); U_ACC2=$(ui_sgr "$3" "$4"); U_ACCB=$(ui_sgr "$5" "$6")
}

# ui_size asks the terminal's size of /dev/tty first, in one `stty size`: a script `lein`
# runs has its stdout piped, and `tput` then answers terminfo's default of 80×24.  It sets
# UI_WIDTH and UI_HEIGHT (80 and 24 when the answer is unknown), and UI_MAX, one less than
# the height.  A frame taller than UI_MAX scrolls its own top row off.  The cursor-up that
# erases the frame then lands a row below that top and leaves the row on every repaint.
ui_size() {
  local s c r
  { s=$(stty size </dev/tty); } 2>/dev/null
  c=${s#* }; r=${s% *}
  [[ "$s" =~ ^[0-9]+\ [0-9]+$ ]] || { c=$(tput cols 2>/dev/null); r=$(tput lines 2>/dev/null); }
  [[ "$c" =~ ^[0-9]+$ ]] && (( c >= 40 )) || c=80
  [[ "$r" =~ ^[0-9]+$ ]] && (( r >= 10 )) || r=24
  UI_WIDTH=$c; UI_HEIGHT=$r; UI_MAX=$(( r - 1 ))
}

# ui_cols prints the terminal's width.
ui_cols() { ui_size; printf '%s' "$UI_WIDTH"; }

# ui_dur <seconds> prints 9s, 4m12s or 1h03m.
ui_dur() {
  local s=${1:-0}
  (( s < 0 )) && s=0
  if   (( s < 60 ));   then printf '%ds' "$s"
  elif (( s < 3600 )); then printf '%dm%02ds' $((s / 60)) $((s % 60))
  else                      printf '%dh%02dm' $((s / 3600)) $((s % 3600 / 60))
  fi
}

# ui_clip <text> <cells> cuts plain text to <cells> characters, marking a cut with `…`.
ui_clip() {
  (( ${#1} <= $2 )) && { printf '%s' "$1"; return; }
  printf '%s…' "${1:0:$(($2 - 1))}"
}

# ui_pad <text> <cells> pads plain text to <cells> characters.  printf's width counts
# bytes, so a `…` or a `·` would pad short through it.
ui_pad() {
  (( ${#1} >= $2 )) && { printf '%s' "$1"; return; }
  printf '%s%*s' "$1" $(( $2 - ${#1} )) ""
}

# The braille spinner's ten frames, one per tick.
UI_SPIN=(⠋ ⠙ ⠹ ⠸ ⠼ ⠴ ⠦ ⠧ ⠇ ⠏)

# ui_strip [<file>…] prints the files, or stdin, with every SGR colour escape removed.
ui_strip() { sed 's/\x1b\[[0-9;]*m//g' "$@"; }

# ui_nums <text> [<base escape>] paints each number in <text> in the title colour and the
# rest in <base> (the muted colour by default): the browser sets a region's counts that
# way.  A digit run inside a word (a revision hash, `P7`, `slf4j`) is not a number and
# keeps the base colour.
ui_nums() {
  local s="$1" base="${2-$U_MUTED}" out="" pre num
  local re='^([^0-9]*)([0-9]+([.,:][0-9]+)*[x%]?)(.*)$'
  if (( ! UI_ON )); then printf '%s' "$s"; return; fi
  while [[ "$s" =~ $re ]]; do
    pre="${BASH_REMATCH[1]}"; num="${BASH_REMATCH[2]}"; s="${BASH_REMATCH[4]}"
    if [[ "$pre" =~ [A-Za-z_]$ || "$s" =~ ^[A-Za-z_] ]]; then out+="$pre$num"
    else out+="$pre$U_TITLE$num$base"; fi
  done
  printf '%s%s%s%s' "$base" "$out" "$s" "$U_OFF"
}

# ui_pct_sgr <percent> prints the statusline's gauge colour for a fill: muted under 50,
# amber from 50, red from 80.
ui_pct_sgr() {
  if   (( $1 >= 80 )); then printf '%s' "$U_ERR"
  elif (( $1 >= 50 )); then printf '%s' "$U_WARN"
  else                      printf '%s' "$U_MUTED"
  fi
}

# ui_bar <reached> <total> <width> [<escape> | rainbow]: `━` for the reached share, `╾`
# at its head, `─` in the edge colour for the rest.  The fill takes <escape> (the accent
# by default); `rainbow` or the rainbow palette colours each filled cell by its place
# along the whole bar, so a full bar shows the spectrum.  `${s}` stays braced: in a
# non-UTF-8 locale a bare `$s` followed by a glyph reads the glyph's bytes into the name.
ui_bar() {
  local reached="$1" total="$2" w="$3" col="${4:-$U_ACC}" fill i s="" k last=-1 spec=0
  (( total < 1 )) && total=1
  fill=$(( reached * w / total )); (( fill > w )) && fill=w; (( fill < 0 )) && fill=0
  [[ "$col" == rainbow ]] && { spec=1; col=""; }
  (( UI_RAINBOW && UI_ON )) && [[ "$col" == "$U_ACC" ]] && { spec=1; col=""; }
  (( spec && ! UI_ON )) && spec=0
  (( spec )) || s="${col}"
  for ((i = 0; i < w; i++)); do
    if (( spec && i <= fill && i < w )); then
      k=$(( i * 9 / w ))
      (( k != last )) && { s="${s}${U_RB[k]}"; last=$k; }
    fi
    if   (( i <  fill )); then s="${s}━"
    elif (( i == fill )); then s="${s}╾${U_EDGE}"
    else                       s="${s}─"
    fi
  done
  printf '%s%s' "$s" "$U_OFF"
}

# ui_line <cells> [<from> <of>] prints a rule of `─` <cells> long in the edge colour.
# Under the rainbow palette each cell takes the spectrum's colour at its place among
# <of> cells starting at <from>, so the pieces of one rule draw one spectrum, as
# vaelii.com's header border is drawn under that palette.
ui_line() {
  local w="$1" from="${2:-0}" of="${3:-$1}" i k last=-1 s=""
  (( w < 0 )) && w=0
  (( of < 1 )) && of=1
  if (( UI_RAINBOW && UI_ON )); then
    for ((i = 0; i < w; i++)); do
      k=$(( (from + i) * 9 / of )); (( k > 8 )) && k=8
      (( k != last )) && { s="${s}${U_RB[k]}"; last=$k; }
      s="${s}─"
    done
  else
    s="${U_EDGE}"
    for ((i = 0; i < w; i++)); do s="${s}─"; done
  fi
  printf '%s%s' "$s" "$U_OFF"
}

# ui_rule <cells> <title> [<right>] prints `── title ──…── right ──`, <cells> wide: the
# title in the accent, the counts at the right with their numbers bright.  Both texts
# are plain; the rule shortens to fit them and never wraps.  A <right> too wide loses
# its ` · `-separated fields from the front, so the revision a caller ends it with stays.
# An empty title draws a closing rule, `──…── right ──`.
ui_rule() {
  local w="$1" title="$2" right="${3:-}" fill tail
  if [[ -z "$title" ]]; then              # a closing rule: the counts alone, at the right
    fill=$(( w - (${#right} > 0 ? ${#right} + 4 : 0) ))
    printf '%s' "$(ui_line "$fill" 0 "$w")"
    [[ -n "$right" ]] && printf ' %s %s' "$(ui_nums "$right")" "$(ui_line 2 $(( w - 2 )) "$w")"
    return 0
  fi
  fill=$(( w - 4 - ${#title} - (${#right} > 0 ? ${#right} + 4 : 1) ))
  while (( fill < 2 )) && [[ "$right" == *" · "* ]]; do
    right=${right#* · }; fill=$(( w - 8 - ${#title} - ${#right} ))
  done
  if (( fill < 2 )); then right=""; fill=$(( w - 5 - ${#title} )); fi
  (( fill < 2 )) && fill=2
  tail=$(( ${#right} > 0 ? 2 : 1 ))
  printf '%s %s%s%s%s %s' "$(ui_line 2 0 "$w")" "$U_BOLD" "$U_ACC" "$title" "$U_OFF" \
    "$(ui_line "$fill" $(( 4 + ${#title} )) "$w")"
  if [[ -n "$right" ]]; then printf ' %s ' "$(ui_nums "$right")"; fi
  printf '%s' "$(ui_line "$tail" $(( w - tail )) "$w")"
}

# ---- a block repainted in place ------------------------------------------------
#
# A frame is painted line by line through `ui_paint`, which clears each row before it
# writes and counts it.  The next `ui_frame_start` moves up by that count, so a frame
# that guessed its own height would walk down the screen; `ui_frame_end` blanks the rows
# a taller previous frame left below this one.  A wrapped line is two rows where the count
# holds one, so `ui_paint` cuts a line as wide as the terminal (UI_WIDTH) before its last
# column.  It cuts only where `${#…}` counts characters (UI_UTF8): in a C locale it
# counts bytes, and a box-drawing glyph is three.  A frame also stops at UI_MAX rows, so a
# frame longer than the terminal loses its last rows rather than its first.
UI_BLOCK=0; UI_ROWS=0; UI_WIDTH=0; UI_HEIGHT=24; UI_MAX=23; UI_CUT=""
UI_UTF8=0; _ui_probe="·"; (( ${#_ui_probe} == 1 )) && UI_UTF8=1; unset _ui_probe

# ui_cut <line> <columns> sets UI_CUT to <line> cut after <columns> visible characters,
# its escapes kept, and closed with U_OFF.
ui_cut() {
  local s="$1" n="$2" i=0 vis=0 esc=$'\033\\[[0-9;?]*[A-Za-z]'
  UI_CUT=""
  while (( i < ${#s} && vis < n )); do
    if [[ "${s:i:1}" == $'\033' && "${s:i}" =~ ^$esc ]]; then
      UI_CUT+="${BASH_REMATCH[0]}"; i=$(( i + ${#BASH_REMATCH[0]} )); continue
    fi
    UI_CUT+="${s:i:1}"; i=$(( i + 1 )); vis=$(( vis + 1 ))
  done
  UI_CUT+="$U_OFF"
}
ui_frame_start() {
  ui_size                         # read per frame, so a resize applies on the next tick
  (( UI_BLOCK > 0 )) && printf '\033[%dA' "$UI_BLOCK"
  UI_ROWS=0
}
ui_paint() {
  (( UI_ROWS < UI_MAX )) || return 0
  local s="$1" plain="$1" esc=$'\033\\[[0-9;?]*[A-Za-z]'
  if (( UI_WIDTH > 0 && UI_UTF8 )); then
    while [[ "$plain" =~ $esc ]]; do plain="${plain/"${BASH_REMATCH[0]}"/}"; done
    if (( ${#plain} >= UI_WIDTH )); then ui_cut "$s" $(( UI_WIDTH - 1 )); s="$UI_CUT"; fi
  fi
  printf '\033[K%s\n' "$s"; UI_ROWS=$((UI_ROWS + 1))
}
ui_frame_end() {
  local extra=$(( UI_BLOCK - UI_ROWS )) i
  if (( extra > 0 )); then
    for ((i = 0; i < extra; i++)); do printf '\033[K\n'; done
    printf '\033[%dA' "$extra"
  fi
  UI_BLOCK=$UI_ROWS
}
# ui_frame_erase blanks the last frame and leaves the cursor at its top row.
ui_frame_erase() {
  local i
  (( UI_BLOCK > 0 )) || return 0
  printf '\033[%dA' "$UI_BLOCK"
  for ((i = 0; i < UI_BLOCK; i++)); do printf '\033[K\n'; done
  printf '\033[%dA' "$UI_BLOCK"
  UI_BLOCK=0
}

# ui_watch <pid>[,<pid>…] <frame-fn> [args…] repaints `<frame-fn> args…` once a second
# while any of the pids runs, then erases it.  The cursor is hidden meanwhile.  The sleep
# is backgrounded and waited on: a foreground `sleep` takes the terminal's ^C, and the
# caller's INT trap never runs.  Job control is off for the loop, because a backgrounded
# `sleep` under the caller's `set -m` calls setpgid, which the session sandbox refuses and
# bash reports on stderr while the frame runs.  The caller's stages keep the process groups
# they were spawned in.
ui_watch() {
  local pids="${1//,/ }" p alive had_job=0; shift
  [[ $- == *m* ]] && { had_job=1; set +m; }
  printf '\033[?25l'
  while :; do
    alive=0
    for p in $pids; do kill -0 "$p" 2>/dev/null && alive=1; done
    (( alive )) || break
    ui_frame_start; "$@"; ui_frame_end
    sleep 1 & wait $! 2>/dev/null
  done
  ui_frame_erase
  printf '\033[?25h'
  (( had_job )) && set -m
}

# ui_follow <frame-fn> [args…] repaints `<frame-fn> args…` once a second until it gets
# TERM, then erases the frame.  The caller runs it in the background beside a foreground
# job and sends the TERM once the job ends.  The TERM only sets a flag, and the loop
# reads it between frames, so a signal that lands mid-frame cannot erase from the wrong
# row.  Job control is off for the loop for the reason ui_watch gives.
ui_follow() {
  local stop=0 had_job=0
  [[ $- == *m* ]] && { had_job=1; set +m; }
  trap 'stop=1' TERM
  printf '\033[?25l'
  while (( ! stop )); do
    ui_frame_start; "$@"; ui_frame_end
    (( stop )) && break
    sleep 1 & wait $! 2>/dev/null
  done
  ui_frame_erase
  printf '\033[?25h'
  (( had_job )) && set -m
}
