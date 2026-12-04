#!/bin/bash
# regen.sh NAME...: regenerate the instance directories with gen.py.
# With no argument, lists the known instances. Each line of the table is
#   NAME | tiling spec | L | the two colors certified | parameters and tiling
# as in tools/hypdist/codes.txt (arXiv:2610.03682).
cd "$(dirname "$0")/../.." || exit 2
H=QEC/Stabilizer/Codes/HyperbolicColor
table() { cat <<'TABLE'
C1344    | RPH85.40          | 1 | 0,1 | [[1344, 340, 10-12]]    | 8.8.8 (4,4,4)_271
C2688    | REL788.1          | 1 | 0,2 | [[2688, 1636, 6-8]]     | 14.16.16 (7,8,8)_189
C4896    | PGL:17/4,6,6#1    | 1 | 0,2 | [[4896, 2044, 8-10]]    | 8.12.12 PGL(2,17)
C12180   | PSL:29/5,5,5#1    | 1 | 0,1 | [[12180, 4876, 8-10]]   | 10.10.10 PSL(2,29)
C13680   | PGL:19/4,4,5#0/x2 | 1 | 0,1 | [[13680, 4108, 8-12]]   | 8.8.10 PGL(2,19)xZ2`, one of a mirror pair
C15600   | PSL:25/4,4,4/x2   | 1 | 0,1 | [[15600, 3904, 10-14]]  | 8.8.8 PSL(2,25)xZ2
C1600    | RPH26.6           | 2 | 0,1 | [[1600, 104, 14-16]]    | 8.8.8 (4,4,4)_109
C5376a   | RPH85.40          | 2 | 0,1 | [[5376, 340, 18-20]]    | 8.8.8 (4,4,4)_271
C31200   | PSL:25/4,4,4      | 2 | 0,1 | [[31200, 1954, 22-24]]  | 8.8.8 PSL(2,25)
C2048    | RPH9.12           | 4 | 1,2 | [[2048, 36, 20-24]]     | 8.8.8 (4,4,4)_58
C5376b   | RPH22.8           | 4 | 0,1 | [[5376, 88, 26-28]]     | 8.8.8 (4,4,4)_96
C21504   | RPH85.40          | 4 | 0,1 | [[21504, 340, 36-38]]   | 8.8.8 (4,4,4)_271
C97152a  | PSL:23/4,4,4      | 4 | 0,1 | [[97152, 1522, 42-44]]  | 8.8.8 PSL(2,23)
C124800  | PSL:25/4,4,4      | 4 | 0,1 | [[124800, 1954, 42-46]] | 8.8.8 PSL(2,25)
C97152b  | PSL:23/6,6,6      | 4 | 0,1 | [[97152, 3040, 26-32]]  | 12.12.12 PSL(2,23)
C6912    | RPH55.86          | 4 | 0,2 | [[6912, 220, 20-24]]    | 12.12.12 (6,6,6)_445
C10976   | RPH99.48          | 4 | 0,1 | [[10976, 396, 22-24]]   | 14.14.14 (7,7,7)_16
C12288   | RPH65.66          | 4 | 1,2 | [[12288, 260, 26-28]]   | 8.8.12 (4,4,6)_211
C21120   | PGL:11/4,4,6#1    | 4 | 1,2 | [[21120, 444, 30-32]]   | 8.8.12 (4,4,6)_340
C23040   | REL566.1          | 4 | 0,1 | [[23040, 676, 24-28]]   | 10.12.12 (5,6,6)_130
C34944   | PSL:13/6,6,6/x2   | 4 | 0,1 | [[34944, 1096, 26-30]]  | 12.12.12 (6,6,6)_2819
C78336   | PSL:17/8,8,8#1/x2 | 4 | 0,1 | [[78336, 3064, 24-28]]  | 16.16.16 PSL(2,17)xZ2
C80640   | S:7/5,6,6#2       | 4 | 0,2 | [[80640, 2356, 30-32]]  | 10.12.12 S7`, one of a mirror pair
C194304  | PGL:23/6,8,8#0    | 4 | 0,2 | [[194304, 7088, 30-32]] | 12.16.16 PGL(2,23)
C238080  | PSL:31/8,8,8#0    | 4 | 0,1 | [[238080, 9304, 20-32]] | 16.16.16 PSL(2,31)
TABLE
}
trim() { echo "$1" | sed 's/^ *//; s/ *$//'; }
if [ $# -eq 0 ]; then table | cut -d'|' -f1 | tr -d ' ' | tr '\n' ' '; echo; exit 0; fi
for name in "$@"; do
  line=$(table | awk -F'|' -v n="$name" '{ k = $1; gsub(/ /, "", k); if (k == n) print }')
  if [ -z "$line" ]; then echo "unknown instance $name"; exit 2; fi
  spec=$(trim "$(echo "$line" | cut -d'|' -f2)"); L=$(trim "$(echo "$line" | cut -d'|' -f3)")
  cols=$(trim "$(echo "$line" | cut -d'|' -f4)"); par=$(trim "$(echo "$line" | cut -d'|' -f5)")
  til=$(trim "$(echo "$line" | cut -d'|' -f6)")
  case "$til" in *mirror*) tail=")." ;; *) tail="\`)." ;; esac
  python3 scripts/hypcolor/gen.py "$spec" "$L" "$name" "$H/$name" "$cols" \
    "The paper quotes it as \`$par\` (tiling \`$til$tail" || exit 1
done
