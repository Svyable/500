#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
lean --version
if grep -nE '\b(sorry|admit|native_decide|axiom)\b' *.lean; then exit 1; fi
MATHLIB_NO_CACHE_ON_UPDATE=1 lake update
lake exe cache get Mathlib.Combinatorics.Matroid.Basic Mathlib.Combinatorics.Hall.Basic Mathlib.Algebra.Order.BigOperators.Group.Finset Mathlib.Tactic.FinCases Mathlib.Tactic.IntervalCases Mathlib.Data.Fintype.Perm
lake env lean -DwarningAsError=true Rota.lean
