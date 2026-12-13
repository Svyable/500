#!/usr/bin/env bash
set -euo pipefail
ulimit -s 65536
export LEAN_NUM_THREADS=1
lake build Challenge
lake --wfail build Solution
mapfile -t labels < <(python3 -c 'import json; print(*json.load(open("comparator.json"))["theorem_names"], sep="\n")')
test "${#labels[@]}" = 8
mkdir -p .lake/verify
# Match Lake 4.36.0 CLI/Check.lean primitiveTargets and builtinTargets.
builtins=(Quot Quot.mk Quot.lift Quot.ind propext Classical.choice Quot.sound
  Nat.add Nat.sub Nat.mul Nat.pow Nat.gcd Nat.div Nat.mod Nat.beq Nat.ble
  Nat.land Nat.lor Nat.xor Nat.shiftLeft Nat.shiftRight String.ofList Char.ofNat
  List eagerReduce Nat String String.mk Char optParam autoParam semiOutParam outParam)
for file in Challenge Solution; do
  lake env leanexport "$file" -- "${builtins[@]}" "${labels[@]}" > ".lake/verify/$file.ndjson"
done
lake comparator --challenge-from-export=.lake/verify/Challenge.ndjson \
  --solution-from-export=.lake/verify/Solution.ndjson
