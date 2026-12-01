#!/usr/bin/env bash
# scripts/lib/shard-rows.sh — one row per `lein test-parallel` shard, read off the files
# the run writes into its log directory: test.assign, test.shard-<b>.log and
# test.timing-<b>.tsv.  test-parallel.sh paints the rows in its own frame, and gate.sh
# under its test stage's bar.
#
# Sourced, never executed, after scripts/lib/ui.sh.  The caller sets COLS and
# FRAME_TICK; UI_SPIN comes from ui.sh.

# shard_done <dir> <b> succeeds once shard b has written its exit marker.
shard_done() { grep -q '^SHARD-EXIT:' "$1/test.shard-$2.log" 2>/dev/null; }

# shard_row <dir> <b> <t0> <end> [<indent>] prints shard b's row.  The bar is the predicted
# seconds (test.assign) of the namespaces it has finished (test.timing-<b>.tsv) against its
# total.  A running shard shows its count, its time from <t0>, an estimate of the time left
# and the namespace it is in.  A finished shard shows its verdict and its time to <end>,
# the clock its exit marker was first seen at.
shard_row() {
  local dir="$1" b="$2" t0="$3" end="$4" ind="${5:-  }" log="$1/test.shard-$2.log"
  local tn tp dn dp el left="" cur bad mark col="$U_ACC" text room
  read -r tn tp < <(awk -F'\t' -v b="$b" '$1 == b { n++; s += $3 } END { printf "%d %d\n", n, s }' \
    "$dir/test.assign")
  read -r dn dp < <(awk -F'\t' -v b="$b" 'NR == FNR { if ($1 == b) p[$2] = $3; next }
    ($1 in p) { n++; s += p[$1] } END { printf "%d %d\n", n, s }' "$dir/test.assign" \
    "$dir/test.timing-$b.tsv" 2>/dev/null)
  bad=$(grep -aoE '^lein test :only [^ ]+' "$log" 2>/dev/null | sort -u | wc -l | tr -d ' ')
  (( bad > 0 )) && col="$U_ERR"
  if shard_done "$dir" "$b"; then
    if grep -q '^SHARD-EXIT:0$' "$log" && (( bad == 0 )); then mark="${U_OK}✓$U_OFF"; else mark="${U_ERR}✗$U_OFF"; fi
    text="$tn namespaces · $(ui_dur $((end - t0)))"
    (( bad > 0 )) && text+=" · $bad failing"
    printf '%s%s %s%-8s%s %s' "$ind" "$mark" "$U_INK" "shard $b" "$U_OFF" "$(ui_nums "$text")"
    return
  fi
  el=$((SECONDS - t0))
  (( dp > 0 )) && left=" · ~$(ui_dur $(( el * (tp - dp) / dp ))) left"
  text="$dn/$tn · $(ui_dur "$el")$left"
  (( bad > 0 )) && text+=" · $bad failing"
  cur=$(grep -aE '^lein test [A-Za-z0-9._-]+$' "$log" 2>/dev/null | tail -1); cur="${cur#lein test }"; cur="${cur#vaelii.}"
  room=$(( COLS - ${#ind} - 36 - ${#text} ))
  if (( room >= 8 )) && [[ -n "$cur" ]]; then text+=" · $(ui_clip "$cur" "$room")"; fi
  printf '%s%s%s%s %s%-8s%s %s  %s' "$ind" "$U_ACC" "${UI_SPIN[FRAME_TICK % 10]}" "$U_OFF" "$U_INK" \
    "shard $b" "$U_OFF" "$(ui_bar "$dp" "$tp" 20 "$col")" "$(ui_nums "$text")"
}
