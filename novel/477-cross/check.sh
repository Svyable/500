#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
d=$(mktemp -d)
trap 'rm -rf "$d"' EXIT
cp DoubleTarget.lean Double.lean Family.lean Stair.lean Lift.lean Minimum.lean Solution.lean Target.lean Control.lean comparator.json "$d/"
cp ../477-clock/Target.lean "$d/ClockBase.lean"
sed '1s/import Target/import ClockBase/' ../477-clock/Bridge.lean > "$d/ClockProof.lean"
cp ../477-pivot/Target.lean "$d/PivotBase.lean"
sed '1s/import Target/import PivotBase/' ../477-pivot/Solution.lean > "$d/PivotProof.lean"
sed 's/@HOLE@/sorry/g' Challenge.lean.in > "$d/Challenge.lean"
cd "$d"
echo leanprover/lean4:v4.36.0 > lean-toolchain
export LEAN_PATH="$PWD"
lean --version | grep -F 'version 4.36.0,'
export PATH="$(lean --print-prefix)/bin:$PATH"
for mod in ClockBase ClockProof PivotBase PivotProof Target DoubleTarget Double Family Lift Stair Minimum Solution Control; do
  if grep -En '\b(sorry|sorryAx|admit|axiom|native_decide|unsafe|implemented_by)\b' "$mod.lean"; then exit 1; fi
  lean -j1 -DwarningAsError=true -o "$mod.olean" "$mod.lean" | tee "$mod.log"
  leanchecker --verbose "$mod"
done
grep -Fxq "'Cross.universal' depends on axioms: [propext, Classical.choice, Quot.sound]" Solution.log
grep -Fxq "'Cross.cross' depends on axioms: [propext, Classical.choice, Quot.sound]" Solution.log
grep -Fxq "'Cross.minimum' depends on axioms: [propext, Classical.choice, Quot.sound]" Solution.log
grep -Fxq "'Cross.staircase' depends on axioms: [propext, Classical.choice, Quot.sound]" Solution.log
grep -Fxq "'Cross.largeGap' depends on axioms: [propext, Classical.choice, Quot.sound]" Solution.log
# The hole is solely in the independent statement template.
lean -o Challenge.olean Challenge.lean
# Include the primitive declarations compared by Lake even if unused in a target.
names="Nat.gcd Nat Nat.zero Nat.succ Nat.add Nat.sub Nat.mul Nat.pow Nat.div Nat.mod Nat.beq Nat.ble Nat.land Nat.lor Nat.xor Nat.shiftLeft Nat.shiftRight String String.mk String.ofList Char Char.ofNat List List.nil List.cons eagerReduce optParam autoParam semiOutParam outParam Quot Quot.mk Quot.lift Quot.ind propext Classical.choice Quot.sound Cross.universal Cross.cross Cross.minimum Cross.staircase Cross.largeGap"
for mod in Challenge Solution; do
  leanexport "$mod" -- $names > "$mod.ndjson"
done
lake comparator --challenge-from-export Challenge.ndjson --solution-from-export Solution.ndjson
# Close a cycle instead of adding the last fresh vertex.
sed 's/(2,2)/(0,2)/' Control.lean > Bad.lean
if lean Bad.lean > bad.log 2>&1; then exit 1; fi
grep -F 'is false' bad.log
