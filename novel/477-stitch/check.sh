#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
d=$(mktemp -d)
trap 'rm -rf "$d"' EXIT
cp *.lean comparator.json "$d/"
sed 's/@HOLE@/sorry/g' Challenge.lean.in > "$d/Challenge.lean"
cd "$d"
echo leanprover/lean4:v4.36.0 > lean-toolchain
export LEAN_PATH="$PWD"
lean --version | grep -F 'version 4.36.0,'
export PATH="$(lean --print-prefix)/bin:$PATH"
for mod in Spec Tile Gap Batch Exact Grid Rows Collision Forced Repair Solution; do
  if grep -En '\b(sorry|sorryAx|admit|axiom|native_decide|unsafe|implemented_by)\b' "$mod.lean"; then exit 1; fi
  lean -j1 -DwarningAsError=true -o "$mod.olean" "$mod.lean" | tee "$mod.log"
  leanchecker --verbose "$mod"
done
for t in rules criterion compatible collection coordinates coordinated necessary displacement; do
  grep -Fxq "'Stitch.$t' depends on axioms: [propext, Classical.choice, Quot.sound]" Solution.log
done
# The eight holes are solely in the independent statement template.
lean -o Challenge.olean Challenge.lean
# Include the primitive declarations compared by Lake even if unused in a target.
names="Nat.gcd Nat Nat.zero Nat.succ Nat.add Nat.sub Nat.mul Nat.pow Nat.div Nat.mod Nat.beq Nat.ble Nat.land Nat.lor Nat.xor Nat.shiftLeft Nat.shiftRight String String.mk String.ofList Char Char.ofNat List List.nil List.cons eagerReduce optParam autoParam semiOutParam outParam Quot Quot.mk Quot.lift Quot.ind propext Classical.choice Quot.sound Stitch.rules Stitch.criterion Stitch.compatible Stitch.collection Stitch.coordinates Stitch.coordinated Stitch.necessary Stitch.displacement"
for mod in Challenge Solution; do
  leanexport "$mod" -- $names > "$mod.ndjson"
done
lake comparator --challenge-from-export Challenge.ndjson --solution-from-export Solution.ndjson
cat > Bad.lean <<'LEAN'
import Spec
open Stitch
-- A bridge moved one vertex off the complementary rank.
example : ((join (path 2) (path 2) 0 1).edges.map total).sum =
    (List.range 11).sum := by decide +kernel
LEAN
if lean Bad.lean > bad.log 2>&1; then exit 1; fi
grep -F 'is false' bad.log
