#!/bin/bash
# build.sh NAME...: build the instances one Lean file at a time, each under the
# memory guard (scripts/hypcolor/guard.sh), in dependency order. Lake would
# otherwise start several check files at once. Stops at the first failure.
# Prints one line per file: seconds, the generator's estimate, guard summary.
cd "$(dirname "$0")/../.." || exit 2
H=QEC/Stabilizer/Codes/HyperbolicColor
for name in "$@"; do
  echo "=== $name $(date +%H:%M:%S)"
  t00=$(date +%s)
  for f in $H/$name/Data.lean $H/$name/Color*Data.lean $H/$name/Check*.lean $H/$name/Code.lean; do
    mod=$(echo "${f%.lean}" | tr / .)
    est=$(grep -o "Estimated time [0-9]* s" "$f" | grep -o "[0-9]*")
    t0=$(date +%s)
    out=$(GUARD_SECS=${GUARD_SECS:-290} scripts/hypcolor/guard.sh env LEAN_NUM_THREADS=1 lake build "$mod" 2>&1)
    rc=$?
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
