#!/usr/bin/env bash
set -euo pipefail
case "$1" in
  1) bound=742359; rows=23006 ;;
  2) bound=728907; rows=23968 ;;
  *) exit 2 ;;
esac
mod="Grid$1"
mkdir -p receipts
export LEAN_PATH="$PWD/receipts"
g++ -Wall -Wextra -Werror -O3 -std=c++17 packs.cpp -o packs
./packs 89 "$1" 420000 64 > stream
test "$(wc -l < stream)" = "$rows"
sha256sum stream
python3 grid.py 89 "$1" "$bound" < stream > "$mod.lean"
for unit in Basic Bridge "${mod}Slot"; do
  lean -DwarningAsError=true -o "receipts/$unit.olean" "$unit.lean"
done
# Every job starts with fresh inputs. Root explicitly imports every required part.
printf '%s\n' "${mod}"{Part,Carry}*.lean | sort > units
test "$(grep -c Part units)" = 128
sha256sum $(cat units) > sources.sha256
run_unit() {
  local file="$1" out="receipts/${1%.lean}.olean"
  /usr/bin/time -f "$file wall %e s, peak RSS %M KiB" lean -j1 -s 65536 -DwarningAsError=true -o "$out" "$file"
}
export -f run_unit
xargs -n1 -P2 bash -ec 'run_unit "$1"' -- < units
sha256sum -c --quiet sources.sha256
run_unit "${mod}Root.lean"
leanchecker -v "${mod}Root"
