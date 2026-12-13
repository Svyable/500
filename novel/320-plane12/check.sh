#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
lean --version
if grep -nE '\b(sorry|admit|native_decide|axiom)\b' *.lean; then exit 1; fi
MATHLIB_NO_CACHE_ON_UPDATE=1 lake update
lake exe cache get Mathlib.Algebra.Order.BigOperators.Group.Finset Mathlib.Tactic.Linarith Mathlib.Tactic.NormNum Mathlib.Tactic.Ring Mathlib.Tactic.IntervalCases Mathlib.Algebra.BigOperators.Ring.Finset
audit=$(mktemp)
trap 'rm -f "$audit"' EXIT
lake env lean -DwarningAsError=true Ternary.lean | tee "$audit"
for name in no_aligned no_shifted no_regular_cover Arc.no_ternary_arc singleton_bound profile_cases Palette.flat Nine.normalized; do
  grep -F "'ProofAtlas500.Plane12.$name' depends on axioms: [" "$audit" |
    grep -Ex ".*depends on axioms: \\[(propext|Classical.choice|Quot.sound)(, (propext|Classical.choice|Quot.sound))*\\]"
done
python3 -O example.py
lake env lean -DwarningAsError=true Residual.lean | tee "$audit"
for name in residual_counts uniform_gram_fails residual_collapse; do
  grep -E "'ProofAtlas500.Plane12Residual.$name' (does not depend on any axioms|depends on axioms: \[(propext|Classical.choice|Quot.sound)(, (propext|Classical.choice|Quot.sound))*\])" "$audit" >/dev/null
  echo "axioms ok: $name"
done
python3 -O check_residual.py
lake env bash subplanes.sh
