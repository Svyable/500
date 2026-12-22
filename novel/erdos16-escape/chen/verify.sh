#!/usr/bin/env bash
set -euo pipefail
export LEAN_PATH=".:${LEAN_PATH:-}"
cp ../Escape.lean ../Finite.lean .
lean -o Escape.olean Escape.lean
lean -o Finite.olean Finite.lean
cat > Inputs.lean <<'LEAN'
import ErdosProblems.Erdos851.UniformBetaEstimates
#print axioms Erdos851.uniform_beta_cardinal_estimates
#print axioms Erdos387.PNT_fixed_modulus
LEAN
lean Inputs.lean
