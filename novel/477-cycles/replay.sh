#!/usr/bin/env bash
# Run in the graph replay directory after its three checked prerequisites.
set -euo pipefail
src=$(dirname "$0")
cp "$src"/{Cycles,Small,Barrier}.lean "$src/cycles.json" .
sed 's/@HOLE@/sorry/g' "$src/CycleChallenge.lean.in" > CycleChallenge.lean
export PATH="$(lean --print-prefix)/bin:$PATH"
for mod in Cycles Small Barrier; do
  if grep -En '\b(sorry|sorryAx|admit|axiom|native_decide|unsafe|implemented_by)\b' "$mod.lean"; then exit 1; fi
  lean -DwarningAsError=true -o "$mod.olean" "$mod.lean" | tee "$mod.log"
  leanchecker --verbose "$mod"
done
for t in Pendant.pathPressure Pendant.leafPressure PendantGraph.barrier; do
  grep -Fxq "'$t' depends on axioms: [propext, Classical.choice, Quot.sound]" Cycles.log Barrier.log
done
grep -Fxq "'PendantGraph.sharp' depends on axioms: [propext, Classical.choice, Quot.sound]" Barrier.log
lean -o CycleChallenge.olean CycleChallenge.lean
names="Nat Nat.zero Nat.succ Nat.add Nat.sub Nat.mul Nat.pow Nat.div Nat.mod Nat.beq Nat.ble Nat.land Nat.lor Nat.xor Nat.shiftLeft Nat.shiftRight String String.mk String.ofList Char Char.ofNat List List.nil List.cons eagerReduce optParam autoParam semiOutParam outParam Quot Quot.mk Quot.lift Quot.ind propext Classical.choice Quot.sound Pendant.pathPressure Pendant.leafPressure PendantGraph.barrier PendantGraph.sharp"
for mod in CycleChallenge Barrier; do
  leanexport "$mod" -- $names > "$mod.ndjson"
done
lake comparator --config cycles.json --challenge-from-export CycleChallenge.ndjson --solution-from-export Barrier.ndjson
# Label one attached to six instead of five destroys the weight involution.
sed 's/0,5,4,6,3,0,0/0,6,4,6,3,0,0/' Barrier.lean > Broken.lean
if lean Broken.lean > broken.log 2>&1; then exit 1; fi
grep -Fq 'is false' broken.log
echo 'Rejected altered six-edge path'
