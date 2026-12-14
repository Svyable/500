#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
ulimit -s 65536
lean --version
if grep -nE '\b(sorry|admit|sorryAx|axiom|native_decide|ofReduceBool|trustCompiler)\b' \
  Base.lean Geometry.lean Conflict.lean Packing.lean Census.lean Projection.lean FiniteBound.lean Solution.lean Alternate.lean Anchored.lean Attainment.lean AllDegrees.lean Extremal.lean SizeMoment.lean Signed.lean PairBudget.lean Uniform.lean Transport.lean Simplex.lean Slice.lean; then
  exit 1
fi
if [[ "${1:-}" != "--offline" ]]; then
  lake exe cache get Mathlib.Analysis.Real.Sqrt Mathlib.Data.Finset.Card \
    Mathlib.Data.Fintype.Pi Mathlib.Data.Fintype.BigOperators \
    Mathlib.Algebra.Order.BigOperators.Group.Finset Mathlib.Algebra.BigOperators.Ring.Finset \
    Mathlib.Algebra.Order.Field.Rat Mathlib.Tactic.Linarith Mathlib.Tactic.Ring Mathlib.Tactic.IntervalCases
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
       Contact399.finite_signed Trifference.four_sqrt_two_29
       Contact399.budget Contact399.finite_pairs Trifference.four_sqrt_two_18
       Contact399.shifted Contact399.uniform_saving Trifference.four_sqrt_two_all
       Contact399.transport Contact399.leading_gap Contact399.below Contact399.saturation
       Contact399.slice_count Contact399.arm_injective Contact399.slice_plane
       Contact399.census Contact399.plane_bound Contact399.sparse_planes)
{
  echo 'import Solution'; echo 'import Extremal'; echo 'import SizeMoment'; echo 'import Signed'; echo 'import PairBudget'; echo 'import Uniform'; echo 'import Transport'; echo 'import Simplex'; echo 'import Slice'
  for name in "${names[@]}"; do echo "#print axioms $name"; done
} > "$tmp/Audit.lean"
lean -DwarningAsError=true "$tmp/Audit.lean" | tee "$tmp/log"
for name in "${names[@]}"; do
  grep -Fxq "'$name' depends on axioms: [propext, Classical.choice, Quot.sound]" "$tmp/log"
done
export LEAN_NUM_THREADS=1
for m in Base Geometry Conflict Packing Census Projection FiniteBound Solution Alternate Anchored Attainment AllDegrees Extremal SizeMoment Signed PairBudget Uniform Transport Simplex Slice; do
  leanchecker --verbose "$m"
done
REPLAY
python3 -B -O blocks.py
python3 -B -O shared.py
