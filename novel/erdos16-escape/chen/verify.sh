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
if grep -En '\b(sorry|axiom|admit|native_decide)\b' ./*.lean; then exit 1; fi
for mod in Bridge Supply Changes OverlapBudget Row Moments Analytic Chen Twist Thin Dichotomy Classification SparseRomanoff; do
  lean -DwarningAsError=true -o "$mod.olean" "$mod.lean" | tee "$mod.log"
done
for decl in energy supply chen chenZero uniformDefect directedChanges \
    rotate anchors exponentDichotomy uniformThinning oscillation \
    rowEnergy uniformThinningLinear oscillationLinear targetsUpper; do
  grep -F "'Escape.$decl' depends on axioms:" Chen.log Classification.log |
    grep -Eq '\[(propext|Classical\.choice|Quot\.sound)(, (propext|Classical\.choice|Quot\.sound))*\]$'
done
for decl in sparseRomanoff sparseDensity lowerDensity_pos_of_count rootPowerRomanoff; do
  grep -F "'Escape.$decl' depends on axioms:" SparseRomanoff.log |
    grep -Eq '\[(propext|Classical\.choice|Quot\.sound)(, (propext|Classical\.choice|Quot\.sound))*\]$'
done
for decl in certificate identical_attains additive_fails; do
  grep -F "'OverlapBudget.$decl' depends on axioms:" Classification.log |
    grep -Eq '\[(propext|Classical\.choice|Quot\.sound)(, (propext|Classical\.choice|Quot\.sound))*\]$'
done
for mod in Escape Finite Bridge Supply Changes OverlapBudget Row Moments Analytic Chen Twist Thin Dichotomy Classification SparseRomanoff; do
  leanchecker --verbose "$mod"
done
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
sed 's/(h : n ≡ 2\^k\*r \[MOD q\])/(h : n ≡ 2^(k+1)*r [MOD q])/' Twist.lean > "$tmp/BadRotation.lean"
if lean "$tmp/BadRotation.lean" > "$tmp/negative" 2>&1; then exit 1; fi
grep -Fi 'type mismatch' "$tmp/negative"
grep -F '2 ^ (k + 1) * r' "$tmp/negative"
grep -F '2 ^ k * r' "$tmp/negative"
