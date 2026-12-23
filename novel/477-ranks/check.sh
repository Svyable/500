#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
d=$(mktemp -d)
trap 'rm -rf "$d"' EXIT
cp *.lean comparator.json "$d/"
for mod in Spec Tile Gap Batch Grid Rows Collision Forced Repair; do
  cp "../477-stitch/$mod.lean" "$d/"
done
sed 's/@HOLE@/sorry/g' Challenge.lean.in > "$d/Challenge.lean"
cd "$d"
echo leanprover/lean4:v4.36.0 > lean-toolchain
export LEAN_PATH="$PWD"
lean --version | grep -F 'version 4.36.0,'
export PATH="$(lean --print-prefix)/bin:$PATH"
for mod in Spec Tile Gap Batch Grid Rows Collision Forced Repair Count Shape Scale Local Ledger Balance Peak Close Target Control Solution; do
  if grep -En '\b(sorry|sorryAx|admit|axiom|native_decide|unsafe|implemented_by)\b' "$mod.lean"; then exit 1; fi
  lean -j1 -DwarningAsError=true -o "$mod.olean" "$mod.lean" | tee "$mod.log"
  leanchecker --verbose "$mod"
done
for t in unbounded; do
  grep -Fxq "'Stitch.$t' depends on axioms: [propext, Classical.choice, Quot.sound]" Solution.log
done
# The hole is solely in the independent statement template.
lean -o Challenge.olean Challenge.lean
# Include the primitive declarations compared by Lake even if unused in a target.
names="Nat.gcd Nat Nat.zero Nat.succ Nat.add Nat.sub Nat.mul Nat.pow Nat.div Nat.mod Nat.beq Nat.ble Nat.land Nat.lor Nat.xor Nat.shiftLeft Nat.shiftRight String String.mk String.ofList Char Char.ofNat List List.nil List.cons eagerReduce optParam autoParam semiOutParam outParam Quot Quot.mk Quot.lift Quot.ind propext Classical.choice Quot.sound Stitch.unbounded"
for mod in Challenge Solution; do
  leanexport "$mod" -- $names > "$mod.ndjson"
done
lake comparator --challenge-from-export Challenge.ndjson --solution-from-export Solution.ndjson
# Moving the leaf from the middle row to zero permits a stable insertion
# at the maximum. The analogous obstruction must fail on this witness.
sed "s/edits 6 fixedOrder=\[\]/0 < (edits 6 fixedOrder).length/" Control.lean > Bad.lean
if lean Bad.lean > bad.log 2>&1; then exit 1; fi
grep -F 'is false' bad.log
