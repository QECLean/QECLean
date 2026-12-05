#!/bin/bash
# build.sh NAME...: build the instances one Lean file at a time, each under the
# memory guard (scripts/hypcolor/guard.sh), in dependency order. Lake would
# otherwise start several check files at once. Stops at the first failure.
# Prints one line per file: seconds, the generator's estimate, guard summary.
# When the guard stops a file because the machine is short of memory (other
# programs), the file is tried again once memory is back, up to BUILD_TRIES
# times (default 4), waiting up to BUILD_WAIT seconds each time (default 1200).
# A file killed well after the time cap was interrupted by the machine going
# to sleep (the cap is wall-clock time): it is tried again, up to 10 times.
# With BUILD_NEED_AC=1 every file waits until the machine is on AC power with
# the lid open, so an unattended batch neither drains the battery nor runs in
# the short wake-ups of a closed laptop.
# With BUILD_FROM=Check55 the files before that one (in the order above) are
# skipped: for taking up a batch again without visiting the files already built.
ready() {
  [ "${BUILD_NEED_AC:-0}" = 1 ] || return 0
  pmset -g batt | grep -q "AC Power" || return 1
  ioreg -r -k AppleClamshellState -d 4 | grep -q '"AppleClamshellState" = No'
}
cd "$(dirname "$0")/../.." || exit 2
H=QEC/Stabilizer/Codes/HyperbolicColor
for name in "$@"; do
  echo "=== $name $(date +%H:%M:%S)"
  t00=$(date +%s)
  from=0
  for f in $H/$name/Data.lean $H/$name/Color*Data.lean $H/$name/Check*.lean $H/$name/Code.lean; do
    if [ -n "$BUILD_FROM" ] && [ "$from" != 1 ]; then
      [ "$(basename "${f%.lean}")" = "$BUILD_FROM" ] || continue
      from=1
    fi
    mod=$(echo "${f%.lean}" | tr / .)
    est=$(grep -o "Estimated time [0-9]* s" "$f" | grep -o "[0-9]*")
    t0=$(date +%s)
    try=0
    naps=0
    while :; do
      until ready; do /bin/sleep 60; done
      out=$(GUARD_SECS=${GUARD_SECS:-290} scripts/hypcolor/guard.sh env LEAN_NUM_THREADS=1 lake build "$mod" 2>&1)
      rc=$?
      try=$((try + 1))
      # 98: refused for lack of memory; 99 with "available" under the floor: killed for it
      short=0
      [ $rc -eq 98 ] && short=1
      if [ $rc -eq 99 ]; then
        av=$(echo "$out" | sed -n 's/.*KILL after [0-9]*s (tree rss [0-9]* MB, available \([0-9]*\) MB).*/\1/p' | tail -1)
        [ -n "$av" ] && [ "$av" -lt "${GUARD_FLOOR_MB:-3000}" ] && short=1
      fi
      el=$(echo "$out" | sed -n 's/.*KILL after \([0-9]*\)s .*/\1/p' | tail -1)
      if [ $rc -eq 99 ] && [ $short -ne 1 ] && [ -n "$el" ] &&
          [ "$el" -gt $(( ${GUARD_SECS:-290} + 20 )) ] && [ $naps -lt 10 ]; then
        naps=$((naps + 1)); try=$((try - 1))
        echo "$(basename "$f") interrupted by sleep (killed after ${el}s), again"
        continue
      fi
      if [ $short -ne 1 ] || [ $try -ge "${BUILD_TRIES:-4}" ]; then break; fi
      echo "$(basename "$f") short of memory (try $try), waiting"
      w=0
      while [ $w -lt "${BUILD_WAIT:-1200}" ]; do
        a=$(vm_stat | awk '/page size of/ {ps=$8} /Pages free|Pages inactive|Pages speculative|Pages purgeable/ {gsub("\\.","",$NF); s+=$NF} END {printf "%d", s*ps/1048576}')
        [ "$a" -ge $(( ${GUARD_FLOOR_MB:-3000} + 700 )) ] && break
        /bin/sleep 20; w=$((w + 20))
      done
    done
    t1=$(date +%s)
    echo "$(basename "$f") $((t1 - t0))s est=${est:--} $(echo "$out" | grep "^guard:" | tail -1)"
    if [ $rc -ne 0 ]; then
      echo "$out" | grep -E "^error|guard:" -A12 | grep -v "^trace" | head -40
      echo "=== $name FAILED"
      exit 1
    fi
  done
  echo "=== $name OK in $(( $(date +%s) - t00 ))s"
done
