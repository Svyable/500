#!/usr/bin/env bash
set -euo pipefail
export LEAN_PATH="${LEAN_PATH}:."
cp ../Escape.lean ../Finite.lean .
lean -o Escape.olean Escape.lean
lean -o Finite.olean Finite.lean
cat > Inputs.lean <<'LEAN'
import ErdosProblems.Erdos851.UniformBetaEstimates
#print axioms Erdos851.uniform_beta_cardinal_estimates
#print axioms Erdos387.PNT_fixed_modulus
LEAN
lean Inputs.lean
python3 extract.py
for mod in Bridge Supply Changes Moments Analytic Chen; do
  lean -o "$mod.olean" "$mod.lean" | tee "$mod.log"
done
for decl in energy supply chen chenZero uniformDefect directedChanges; do
  grep -F "'Escape.$decl' depends on axioms:" Chen.log |
    grep -Eq '\[(propext|Classical\.choice|Quot\.sound)(, (propext|Classical\.choice|Quot\.sound))*\]$'
done
for mod in Escape Finite Bridge Supply Changes Moments Analytic Chen; do
  leanchecker --verbose "$mod"
done
