#!/usr/bin/env bash
# Run from a pinned Mathlib checkout after building Transfer and Pack.
set -euo pipefail
case "$1" in
  1) mod=C327Single; bound=749923 ;;
  2) mod=C327Double; bound=737265 ;;
  *) exit 2 ;;
esac
export LEAN_PATH="${LEAN_PATH}:$PWD/receipts"
./packs 43 "$1" 100000 128 | python3 pack.py 43 "$1" "$bound" > "$mod.lean"
for name in "${mod}Slot" "${mod}Part"{00..15} "$mod"; do
  echo "Checking $name"
  test -s "$name.lean"
  sha256sum "$name.lean"
  /usr/bin/time -f "wall %e s, peak RSS %M KiB" lean -j1 -s 65536 -DwarningAsError=true \
    -o "receipts/$name.olean" "$name.lean" | tee result
done
grep -F "'SmoothTransfer.Clique$1.density' depends on axioms: [propext, Classical.choice, Quot.sound]" result
leanchecker -v "$mod"
