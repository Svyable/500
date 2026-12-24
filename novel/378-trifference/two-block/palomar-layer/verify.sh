#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
lean --version | grep -F 'version 4.35.0'
if grep -En '\b(sorry|sorryAx|admit|native_decide|axiom|unsafe)\b' -- $(ls *.lean | grep -v '^Challenge.lean$'); then exit 1; fi
lake exe cache get Mathlib.Data.Fintype.Card Mathlib.Data.Fintype.Prod Mathlib.Data.Fintype.Sum Mathlib.Data.Fintype.Option Mathlib.Data.Fintype.BigOperators Mathlib.Data.Fintype.Pi Mathlib.Data.Fintype.Powerset Mathlib.Algebra.Order.BigOperators.Group.Finset Mathlib.Algebra.BigOperators.Ring.Finset Mathlib.Tactic.Linarith Mathlib.Tactic.Zify
lake build Solution
lake comparator
