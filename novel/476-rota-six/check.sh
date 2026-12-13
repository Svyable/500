#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
lean --version
if grep -nE '\b(sorry|admit|native_decide|axiom)\b' *.lean; then exit 1; fi
MATHLIB_NO_CACHE_ON_UPDATE=1 lake update
lake exe cache get Mathlib.Combinatorics.Matroid.Basic Mathlib.Combinatorics.Hall.Basic Mathlib.Algebra.Order.BigOperators.Group.Finset Mathlib.Tactic.FinCases Mathlib.Tactic.IntervalCases Mathlib.Data.Fintype.Perm
audit=$(mktemp)
trap 'rm -f "$audit"' EXIT
lake env lean -DwarningAsError=true Rota.lean | tee "$audit"
for name in varied rigidity obstruction separate rota_six one_change repair rota_local two_open repair_usable rota_five rota_nearby frozen_three failure_iff; do
  grep -Fqx "'ProofAtlas500.Rota.$name' depends on axioms: [propext, Classical.choice, Quot.sound]" "$audit"
done
python3 example.py
