#!/usr/bin/env bash
set -euo pipefail
export LEAN_PATH=".:$LEAN_PATH"
! grep -En '\b(sorry|admit|native_decide|sorryAx)\b|^[[:space:]]*(axiom|constant)[[:space:]]' Solution.lean
lean -DwarningAsError=true -o Solution.olean Solution.lean | tee axioms.log
lean -o Challenge.olean Challenge.lean
names=(ScaledTilt.lower_truncated ScaledTilt.optimum ScaledTilt.optimum_free)
for name in "${names[@]}"; do
  grep -Fx "'$name' depends on axioms: [propext, Classical.choice, Quot.sound]" axioms.log
done
leanchecker Solution
targets=(Quot Quot.mk Quot.lift Quot.ind "${names[@]}" propext Quot.sound Classical.choice
  Nat.add Nat.sub Nat.mul Nat.pow Nat.gcd Nat.div Nat.mod Nat.beq Nat.ble Nat.land Nat.lor
  Nat.xor Nat.shiftLeft Nat.shiftRight String.ofList Char.ofNat List eagerReduce Nat String
  String.mk Char optParam autoParam semiOutParam outParam)
for module in Solution Challenge; do
  leanexport "$module" -- "${targets[@]}" > "$module.ndjson"
done
lake comparator --challenge-from-export Challenge.ndjson --solution-from-export Solution.ndjson
