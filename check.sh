#!/bin/bash
set -euo pipefail
python3 flatten.py
git diff --exit-code -- Challenge.lean
if grep -nE '\b(sorry|admit|native_decide|axiom|sorryAx)\b' *.lean; then exit 1; fi
lake --wfail build Solution Challenge
git diff --exit-code -- lake-manifest.json
lake env lean -DwarningAsError=true Solution.lean | tee audit.log
names=(Erdos709.five_twelfths Erdos709.seventeen_forty_firsts Erdos709.vertical_limit)
for n in Vertical.liftSD Erdos709.transfer "${names[@]}"; do
  grep -Fx "'$n' depends on axioms: [propext, Classical.choice, Quot.sound]" audit.log
done
for m in Core709 Fiber709 Lift709 Patterns709 Hall709 Solution; do
  lake env leanchecker "$m"
  echo "Replayed $m"
done
sed 's/(B := 4) (C := 3)/(B := 4) (C := 2)/' Patterns709.lean > Mutant.lean
if lake env lean Mutant.lean > mutation.log 2>&1; then exit 1; fi
grep -i 'decide.*proved.*proposition' mutation.log
for m in Challenge Solution; do
  lake env leanexport "$m" -- "${names[@]}" Nat.zero Nat.succ Nat.add Nat.sub Nat.mul Nat.pow Nat.gcd Nat.div Nat.mod Nat.beq Nat.ble Nat.land Nat.lor Nat.xor Nat.shiftLeft Nat.shiftRight String.ofList Char.ofNat List eagerReduce Nat String String.mk Char optParam autoParam semiOutParam outParam Quot.sound Quot Quot.mk Quot.lift Quot.ind Classical.choice propext > "$m.ndjson"
done
lake comparator --challenge-from-export Challenge.ndjson --solution-from-export Solution.ndjson
