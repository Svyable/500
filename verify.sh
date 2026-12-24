#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
lean --version | grep -F 'version 4.35.0'
if grep -En '\b(sorry|sorryAx|admit|native_decide|axiom|unsafe)\b' -- $(ls *.lean | grep -v '^Challenge.lean$'); then exit 1; fi
lake exe cache get Mathlib.Data.Fintype.Card Mathlib.Data.Fintype.Prod Mathlib.Data.Fintype.Sum Mathlib.Data.Fintype.Option Mathlib.Data.Fintype.BigOperators Mathlib.Data.Fintype.Pi Mathlib.Data.Fintype.Powerset Mathlib.Algebra.Order.BigOperators.Group.Finset Mathlib.Algebra.BigOperators.Ring.Finset Mathlib.Tactic.Linarith Mathlib.Tactic.Zify
lake build Solution
lake env lean -DwarningAsError=true Rebate.lean | tee audit.log
lake env leanchecker --verbose Rebate
grep -F "'Trifference.ThreeBlock.LayerBook.exact_mixture_closed' depends on axioms: [propext, Classical.choice, Quot.sound]" audit.log
lake comparator --config comparator-atlas378-adjacent-layer.json
