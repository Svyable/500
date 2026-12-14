#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
lean --version
if grep -nE '\b(sorry|admit|native_decide|axiom)\b' *.lean; then exit 1; fi
lean -DwarningAsError=true Goldberg.lean
MATHLIB_NO_CACHE_ON_UPDATE=1 lake update
lake exe cache get Mathlib.Basic.Real.Basic Mathlib.Data.Fintype.Basic Mathlib.Tactic.LinearCombination Mathlib.Tactic.Linarith Mathlib.Tactic.NormNum Mathlib.Tactic.Ring Mathlib.Data.Finset.Max Mathlib.Tactic.FinCases
audit=$(mktemp)
trap 'rm -f "$audit"' EXIT
lake env lean -DwarningAsError=true -o Rigidity.olean Rigidity.lean | tee "$audit"
lake env bash -c 'LEAN_PATH=".:$LEAN_PATH" lean -DwarningAsError=true Global.lean' | tee -a "$audit"
for name in local_rigidity strip_rigidity unit_square_goldberg unit_square_rigidity contact_stability cross_stability unit_square_cross weighted_exclusion unit_square_exclusion unit_square_separation six_contacts global_iff_pinned; do
  grep -Fqx "'ProofAtlas500.Heilbronn.$name' depends on axioms: [propext, Classical.choice, Quot.sound]" "$audit"
done
wide=$(mktemp)
trap 'rm -f "$audit" "$wide"' EXIT
c++ -O3 -std=c++17 -DWIDE -DSCALE=1 tubes.cpp -o "$wide"
report=$("$wide")
printf '%s\n' "$report"
grep -Eq ' coarse=18930$' <<<"$report"
grep -Fxq 'refinement nodes=196102 survivors=2' <<<"$report"
