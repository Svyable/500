#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
d=$(mktemp -d)
trap 'rm -rf "$d"' EXIT
cp Solution.lean Target.lean Control.lean comparator.json "$d/"
cp ../477-clock/Target.lean "$d/ClockBase.lean"
sed '1s/import Target/import ClockBase/' ../477-clock/Bridge.lean > "$d/ClockProof.lean"
sed 's/@HOLE@/sorry/g' Challenge.lean.in > "$d/Challenge.lean"
cd "$d"
echo leanprover/lean4:v4.36.0 > lean-toolchain
export LEAN_PATH="$PWD"
lean --version | grep -F 'version 4.36.0,'
export PATH="$(lean --print-prefix)/bin:$PATH"
for mod in ClockBase ClockProof Target Solution Control; do
  if grep -En '\b(sorry|sorryAx|admit|axiom|native_decide|unsafe|implemented_by)\b' "$mod.lean"; then exit 1; fi
  lean -j1 -DwarningAsError=true -o "$mod.olean" "$mod.lean" | tee "$mod.log"
  leanchecker --verbose "$mod"
done
grep -Fxq "'Pivot.attach' depends on axioms: [propext, Classical.choice, Quot.sound]" Solution.log
grep -Fxq "'Pivot.pair' depends on axioms: [propext, Classical.choice, Quot.sound]" Solution.log
grep -Fxq "'Pivot.profile' depends on axioms: [propext, Quot.sound]" Solution.log
grep -Fxq "'Pivot.spectrum' depends on axioms: [propext, Classical.choice, Quot.sound]" Solution.log
grep -Fxq "'Pivot.criterion' depends on axioms: [propext, Classical.choice, Quot.sound]" Solution.log
grep -Fxq "'Pivot.adjacent' depends on axioms: [propext, Classical.choice, Quot.sound]" Solution.log
# The hole is solely in the independent statement template.
lean -o Challenge.olean Challenge.lean
# Include the primitive declarations compared by Lake even if unused in a target.
names="Nat.gcd Nat Nat.zero Nat.succ Nat.add Nat.sub Nat.mul Nat.pow Nat.div Nat.mod Nat.beq Nat.ble Nat.land Nat.lor Nat.xor Nat.shiftLeft Nat.shiftRight String String.mk String.ofList Char Char.ofNat List List.nil List.cons eagerReduce optParam autoParam semiOutParam outParam Quot Quot.mk Quot.lift Quot.ind propext Classical.choice Quot.sound Pivot.attach Pivot.pair Pivot.profile Pivot.spectrum Pivot.criterion Pivot.adjacent"
for mod in Challenge Solution; do
  leanexport "$mod" -- $names > "$mod.ndjson"
done
lake comparator --challenge-from-export Challenge.ndjson --solution-from-export Solution.ndjson
# Moving the arm length from 3 to 4 loses both orientations.
sed 's/possible 3/possible 4/' Control.lean > Bad.lean
if lean Bad.lean > bad.log 2>&1; then exit 1; fi
grep -F 'is false' bad.log
