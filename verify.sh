#!/usr/bin/env bash
set -euo pipefail
export LEAN_PATH=".:${LEAN_PATH:-}"
names=(CoinStability.integer_piles CoinStability.axis_parallel)
for module in Development Solution Challenge; do
  lean -j3 -DwarningAsError=true -o "$module.olean" "$module.lean" | tee "$module.log"
done
for name in "${names[@]}"; do
  grep -Fx "'$name' depends on axioms: [propext, Classical.choice, Quot.sound]" Solution.log
done
python3 audit.py
sed 's/: r ≤ t\*t := by/: r < t*t := by/' Development.lean > Negative.lean
trap 'rm -f Negative.lean' EXIT
if lean -j3 Negative.lean > negative.log 2>&1; then exit 1; fi
grep -F 'omega could not prove the goal' negative.log
# Match Lake 4.35 Check.lean compareIt, including the primitive kernel targets.
targets=(Quot Quot.mk Quot.lift Quot.ind "${names[@]}" propext Quot.sound Classical.choice
  Nat.add Nat.sub Nat.mul Nat.pow Nat.gcd Nat.div Nat.mod Nat.beq Nat.ble Nat.land Nat.lor
  Nat.xor Nat.shiftLeft Nat.shiftRight String.ofList Char.ofNat List eagerReduce Nat String
  String.mk Char optParam autoParam semiOutParam outParam)
for module in Solution Challenge; do
  leanexport "$module" -- "${targets[@]}" > "$module.ndjson"
done
lake comparator --challenge-from-export Challenge.ndjson --solution-from-export Solution.ndjson
