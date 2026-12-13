#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
lean --version
if grep -nE '\b(sorry|admit|native_decide|axiom|sorryAx|ofReduceBool)\b' *.lean; then exit 1; fi
MATHLIB_NO_CACHE_ON_UPDATE=1 lake update
lake exe cache get Mathlib.Data.Nat.Squarefree Mathlib.Data.Nat.Factorization.Basic Mathlib.Tactic.Ring Mathlib.Tactic.Linarith Mathlib.Tactic.IntervalCases Mathlib.Algebra.Order.BigOperators.Group.Finset
lake env lean -DwarningAsError=true Zaremba.lean
