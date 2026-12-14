#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
ulimit -s 65536
lean --version
if grep -nE '\b(sorry|admit|sorryAx|axiom|native_decide|ofReduceBool|trustCompiler)\b' \
  Base.lean Geometry.lean Conflict.lean Packing.lean Census.lean Projection.lean FiniteBound.lean Solution.lean Alternate.lean Anchored.lean Attainment.lean AllDegrees.lean Extremal.lean SizeMoment.lean MiddleArithmetic.lean MiddleSum.lean MiddleCode.lean; then
  exit 1
fi
if [[ "${1:-}" != "--offline" ]]; then
  lake exe cache get Mathlib.Analysis.Real.Sqrt Mathlib.Data.Finset.Card \
    Mathlib.Data.Fintype.Pi Mathlib.Data.Fintype.BigOperators \
    Mathlib.Algebra.Order.BigOperators.Group.Finset Mathlib.Algebra.BigOperators.Ring.Finset \
    Mathlib.Algebra.Order.Field.Rat Mathlib.Tactic.Linarith Mathlib.Tactic.Ring Mathlib.Tactic.IntervalCases Mathlib.Data.Finset.Powerset Mathlib.Data.Nat.Choose.Basic Mathlib.Tactic.NormNum Mathlib.Algebra.BigOperators.Group.Finset.Sigma Mathlib.Data.Fintype.Fin
fi
lake build Challenge
lake --wfail build Solution
lake env bash <<'REPLAY'
set -euo pipefail
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
names=(Contact399.stability Contact399.finite_bound Contact399.square_bound
       Trifference.explicit_bound Trifference.four_sqrt_two Contact399.unique_anchored
       Contact399.Blocks.tri Contact399.Blocks.degree Contact399.Blocks.live
       Contact399.Blocks.all_degrees Contact399.upper Contact399.attained
       Contact399.finite_size Trifference.four_sqrt_two_39
       ProjectionBridge.fastChoose_eq ProjectionBridge.finite_guards ProjectionBridge.strict_middle ProjectionBridge.projection_polynomial ProjectionBridge.projection_middle Contact399.collNat_cast Contact399.coll_sharp_range Contact399.groupedColl_cast Contact399.groupedColl_upper Contact399.groupedColl_lower Contact399.groupedColl_moment Contact399.groupedColl_truncated Contact399.strict_middle_code Contact399.strict_25 Trifference.four_sqrt_two_25)
{
  echo 'import Solution'; echo 'import Extremal'; echo 'import SizeMoment'; echo 'import MiddleCode'
  for name in "${names[@]}"; do echo "#print axioms $name"; done
} > "$tmp/Audit.lean"
lean -DwarningAsError=true "$tmp/Audit.lean" | tee "$tmp/log"
for name in "${names[@]}"; do
  grep -Fxq "'$name' depends on axioms: [propext, Classical.choice, Quot.sound]" "$tmp/log"
done
export LEAN_NUM_THREADS=1
for m in Base Geometry Conflict Packing Census Projection FiniteBound Solution Alternate Anchored Attainment AllDegrees Extremal SizeMoment MiddleArithmetic MiddleSum MiddleCode; do
  leanchecker --verbose "$m"
done
REPLAY
python3 -B -O blocks.py
python3 -B -O shared.py
