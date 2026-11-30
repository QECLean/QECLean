#!/bin/bash
# guard.sh CMD ARGS...: run a heavy Lean job under a memory guard.
#
# Kills the job's whole process tree when the system's available memory falls
# below GUARD_FLOOR_MB (default 3000), when the tree's resident memory exceeds
# GUARD_RSS_MB (default 9000; resident size overcounts the memory-mapped
# .olean files, so the floor is the real protection), or after GUARD_SECS
# seconds (default 280). Refuses to start when another `lean` compile is
# running or memory is already short. GUARD_TRACE=1 prints the trajectory.
RSS_MB=${GUARD_RSS_MB:-9000}
FLOOR_MB=${GUARD_FLOOR_MB:-3000}
SECS=${GUARD_SECS:-280}
TRACE=${GUARD_TRACE:-0}
avail_mb() {
  vm_stat | awk '/page size of/ {ps=$8} /Pages free|Pages inactive|Pages speculative|Pages purgeable/ {gsub("\\.","",$NF); s+=$NF} END {printf "%d", s*ps/1048576}'
}
tree() {  # pids of the tree rooted at $1
  local p=$1; echo $p
  for c in $(pgrep -P $p 2>/dev/null); do tree $c; done
}
if pgrep -fl "bin/lean .*\.lean" 2>/dev/null | grep -v -- "--worker" >/dev/null; then
  echo "guard: another lean compile is running; not starting" >&2; exit 97
fi
a=$(avail_mb)
if [ "$a" -lt "$FLOOR_MB" ]; then
  echo "guard: only ${a} MB available (< ${FLOOR_MB}); not starting" >&2; exit 98
fi
"$@" &
root=$!
peak=0; minav=$a; t0=$(date +%s); last=0
while kill -0 $root 2>/dev/null; do
  pids=$(tree $root | tr '\n' ',' | sed 's/,$//')
  rss=$(ps -o rss= -p "$pids" 2>/dev/null | awk '{s+=$1} END {printf "%d", s/1024}')
  a=$(avail_mb)
  [ "${rss:-0}" -gt "$peak" ] && peak=$rss
  [ "$a" -lt "$minav" ] && minav=$a
  el=$(( $(date +%s) - t0 ))
  if [ "$TRACE" = 1 ] && [ $el -ge $(( last + 5 )) ]; then
    last=$el; echo "guard: t=${el}s rss ${rss} MB available ${a} MB" >&2
  fi
  if [ "${rss:-0}" -gt "$RSS_MB" ] || [ "$a" -lt "$FLOOR_MB" ] || [ $el -gt $SECS ]; then
    echo "guard: KILL after ${el}s (tree rss ${rss} MB, available ${a} MB)" >&2
    for p in $(tree $root); do kill -9 $p 2>/dev/null; done
    wait $root 2>/dev/null
    echo "guard: peak rss ${peak} MB, min available ${minav} MB" >&2
    exit 99
  fi
  sleep 0.25
done
wait $root; rc=$?
echo "guard: exit $rc, peak rss ${peak} MB, min available ${minav} MB" >&2
exit $rc
