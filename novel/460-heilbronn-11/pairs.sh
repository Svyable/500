#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")"
export LEAN_PATH=.
if grep -En '\b(sorry|admit|native_decide|axiom)\b' Goldberg.lean Pairs/*.lean PairProof.lean; then exit 1; fi
for file in Goldberg Pairs/Base Pairs/Rules; do
  lean -j1 -s32768 -o "$file.olean" "$file.lean"
done
printf '%s\n' Pairs/C*.lean | xargs -P "${JOBS:-2}" -n1 bash -c 'lean -j1 -s32768 -o "${0%.lean}.olean" "$0"'
log=$(mktemp)
trap 'rm -f "$log"' EXIT
lean -j1 -s32768 PairProof.lean | tee "$log"
grep -Fx "'ProofAtlas500.Heilbronn.nine_fixed' depends on axioms: [propext, Classical.choice, Quot.sound]" "$log"
