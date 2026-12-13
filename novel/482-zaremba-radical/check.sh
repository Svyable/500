#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
lean --version
if grep -nE '\b(sorry|admit|native_decide|axiom|sorryAx|ofReduceBool|trustCompiler)\b' \
    Zaremba.lean Audit.lean FCBridge.lean Transfer.lean LocalLift.lean Solution.lean; then
  exit 1
fi
lake exe cache get Mathlib.Data.Nat.Squarefree Mathlib.Data.Nat.Factorization.Basic \
  Mathlib.Tactic.Ring Mathlib.Tactic.IntervalCases Mathlib.Tactic.Linarith \
  Mathlib.Algebra.Order.BigOperators.Group.Finset Mathlib.Data.ENat.Lattice \
  Mathlib.Data.Finset.Lattice.Fold Mathlib.Data.Finset.Max Mathlib.Data.Nat.GCD.Basic \
  Mathlib.Data.ZMod.Basic
lake --wfail build Solution
lake env bash replay.sh
python3 replay.py
