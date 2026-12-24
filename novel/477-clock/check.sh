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
for mod in Target Bridge Tax Solution Control; do
  if grep -En '\b(sorry|sorryAx|admit|axiom|native_decide|unsafe|implemented_by)\b' "$mod.lean"; then exit 1; fi
  lean -j1 -DwarningAsError=true -o "$mod.olean" "$mod.lean" | tee "$mod.log"
  leanchecker --verbose "$mod"
done
grep -Fxq "'Clock.obstruction' depends on axioms: [propext, Classical.choice, Quot.sound]" Solution.log
grep -Fxq "'Clock.actual' depends on axioms: [propext, Classical.choice, Quot.sound]" Solution.log
grep -Fxq "'Clock.pathBudget' depends on axioms: [propext, Classical.choice, Quot.sound]" Solution.log
grep -Fxq "'Clock.degreeBudget' depends on axioms: [propext, Classical.choice, Quot.sound]" Solution.log
grep -Fxq "'Clock.late' depends on axioms: [propext, Quot.sound]" Solution.log
grep -Fxq "'Clock.limit' depends on axioms: [propext, Quot.sound]" Solution.log
# The hole is solely in the independent statement template.
lean -o Challenge.olean Challenge.lean
# Include the primitive declarations compared by Lake even if unused in a target.
names="Nat.gcd Nat Nat.zero Nat.succ Nat.add Nat.sub Nat.mul Nat.pow Nat.div Nat.mod Nat.beq Nat.ble Nat.land Nat.lor Nat.xor Nat.shiftLeft Nat.shiftRight String String.mk String.ofList Char Char.ofNat List List.nil List.cons eagerReduce optParam autoParam semiOutParam outParam Quot Quot.mk Quot.lift Quot.ind propext Classical.choice Quot.sound Clock.obstruction Clock.late Clock.limit Clock.actual Clock.pathBudget Clock.degreeBudget"
for mod in Challenge Solution; do
  leanexport "$mod" -- $names > "$mod.ndjson"
done
lake comparator --challenge-from-export Challenge.ndjson --solution-from-export Solution.ndjson
# The reflected path is graceful. Its labels must fail the unreflected bound.
echo 'example : 12*(12+1) ≤ (6*0+12)*12 + 2*0*0 := by decide' > Bad.lean
if lean Bad.lean > bad.log 2>&1; then exit 1; fi
grep -F 'is false' bad.log
