#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
lean --version | grep 'version 4.36.0,'
if grep -En '\b(sorry|admit|sorryAx|axiom|native_decide|ofReduceBool|trustCompiler)\b' *.lean; then
  exit 1
fi
lake exe cache get Mathlib.Algebra.BigOperators.Ring.Finset Mathlib.Algebra.Order.Field.Rat \
  Mathlib.Data.Finset.Powerset Mathlib.Data.Finset.Range \
  Mathlib.Algebra.Order.BigOperators.Group.Finset Mathlib.Data.Nat.Choose.Basic \
  Mathlib.Data.Fintype.Pi Mathlib.Data.Fintype.Sum Mathlib.Combinatorics.Hall.Finite
lake --wfail build Gap Cut Frame Balance Cycles Pairs Charge Barrier Cover Hall Defect Compress Shadow Excess Descent
lake env bash audit.sh
python3 -O replay.py
python3 -O replay_both.py
python3 -O replay_charge.py
python3 -O replay_hall.py
python3 -O replay_excess.py
