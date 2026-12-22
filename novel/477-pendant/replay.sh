#!/usr/bin/env bash
set -euo pipefail
lean --version | grep -F 'version 4.35.0,'
export PATH="$(lean --print-prefix)/bin:$PATH"
for mod in Pendant Spec Solution; do
  if grep -En '\b(sorry|sorryAx|admit|axiom|native_decide|unsafe|implemented_by)\b' "$mod.lean"; then exit 1; fi
  lean -DwarningAsError=true -o "$mod.olean" "$mod.lean" | tee "$mod.log"
  leanchecker --verbose "$mod"
done
for t in ordered complete; do
  grep -Fxq "'PendantGraph.$t' depends on axioms: [propext, Classical.choice, Quot.sound]" Solution.log
done
# The two holes are solely in the independent statement template.
lean -o Challenge.olean Challenge.lean
# Include the primitive declarations compared by Lake even if unused in a target.
names="Nat Nat.zero Nat.succ Nat.add Nat.sub Nat.mul Nat.pow Nat.div Nat.mod Nat.beq Nat.ble Nat.land Nat.lor Nat.xor Nat.shiftLeft Nat.shiftRight String String.mk String.ofList Char Char.ofNat List List.nil List.cons eagerReduce optParam autoParam semiOutParam outParam Quot Quot.mk Quot.lift Quot.ind propext Classical.choice Quot.sound PendantGraph.ordered PendantGraph.complete"
for mod in Challenge Solution; do
  leanexport "$mod" -- $names > "$mod.ndjson"
done
lake comparator --challenge-from-export Challenge.ndjson --solution-from-export Solution.ndjson
# A different endpoint must fail even with a valid proof of the original.
sed 's/6\*(n\*n)/5*(n*n)/' Challenge.lean > Changed.lean
! cmp -s Challenge.lean Changed.lean
lean -o Changed.olean Changed.lean
leanexport Changed -- $names > Changed.ndjson
if lake comparator --challenge-from-export Changed.ndjson --solution-from-export Solution.ndjson > bad.log 2>&1; then exit 1; fi
cat bad.log
grep -F "Challenge and solution theorem statement do not match: 'PendantGraph.ordered'" bad.log
