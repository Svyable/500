#!/usr/bin/env bash
set -euo pipefail
src="$(cd "$(dirname "$0")" && pwd)"
export LEAN_PATH="$(lake env printenv LEAN_PATH):."
python3 "$src/witness.py"
cp "$src/Bounds.lean" Bounds.lean
lean -DwarningAsError=true -o Bounds.olean Bounds.lean | tee bounds.log
cp "$src/GeneralPosition.lean" GeneralPosition.lean
lean -DwarningAsError=true -o GeneralPosition.olean GeneralPosition.lean | tee -a bounds.log
for t in gp_bound gp_le four Five.five_upper five linear_lower; do
  grep -F "'Erdos104.$t' depends on axioms: [propext, Classical.choice, Quot.sound]" bounds.log
done
sed 's/3 \* gpMax n ≤ n \* (n - 1)/4 * gpMax n ≤ n * (n - 1)/' Bounds.lean > Negative.lean
if lean Negative.lean >negative.log 2>&1; then exit 1; fi
grep -i 'omega could not prove' negative.log
