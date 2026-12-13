#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
lean --version
if grep -nE '\b(sorry|admit|native_decide|axiom)\b' Erdos273Covering.lean; then exit 1; fi
MATHLIB_NO_CACHE_ON_UPDATE=1 lake update
lake exe cache get Mathlib.Algebra.Group.Pointwise.Set.Basic Mathlib.RingTheory.Ideal.Span Mathlib.Data.Fin.VecNotation Mathlib.Tactic.FinCases Mathlib.Tactic.NormNum Mathlib.Tactic.NormNum.Prime
audit=$(mktemp)
trap 'rm -f "$audit"' EXIT
lake env lean -DwarningAsError=true Erdos273Covering.lean | tee "$audit"
for name in cover_mod erdos_273_variants_three; do
  grep -F "'Erdos273.$name' depends on axioms: [" "$audit" |
    grep -Ex ".*depends on axioms: \[(propext|Classical.choice|Quot.sound)(, (propext|Classical.choice|Quot.sound))*\]"
done
python3 check_covering.py
python3 -O check_covering.py
