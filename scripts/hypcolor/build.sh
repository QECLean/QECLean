#!/bin/bash
# build.sh NAME...: build the instances one Lean file at a time, each under the
# memory guard (scripts/hypcolor/guard.sh), in dependency order. Lake would
# otherwise start several check files at once. Stops at the first failure.
# Prints one line per file: seconds, the generator's estimate, guard summary.
# When the guard stops a file because the machine is short of memory (other
# programs), the file is tried again once memory is back, up to BUILD_TRIES
# times (default 4), waiting up to BUILD_WAIT seconds each time (default 1200).
cd "$(dirname "$0")/../.." || exit 2
H=QEC/Stabilizer/Codes/HyperbolicColor
for name in "$@"; do
  echo "=== $name $(date +%H:%M:%S)"
  t00=$(date +%s)
  for f in $H/$name/Data.lean $H/$name/Color*Data.lean $H/$name/Check*.lean $H/$name/Code.lean; do
    mod=$(echo "${f%.lean}" | tr / .)
    est=$(grep -o "Estimated time [0-9]* s" "$f" | grep -o "[0-9]*")
    t0=$(date +%s)
    try=0
    while :; do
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
