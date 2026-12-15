#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
ulimit -s 65536
lean --version
if grep -nE '\b(sorry|admit|sorryAx|axiom|native_decide|ofReduceBool|trustCompiler)\b' \
  Base.lean Geometry.lean Conflict.lean Packing.lean Census.lean Projection.lean FiniteBound.lean Solution.lean Alternate.lean Anchored.lean Attainment.lean AllDegrees.lean Extremal.lean SizeMoment.lean Signed.lean PairBudget.lean Uniform.lean TruncatedSaving.lean Transport.lean Simplex.lean Slice.lean SharpDecay.lean Balanced.lean GeometricSquare.lean NextRemainder.lean; then
  exit 1
fi
if [[ "${1:-}" != "--offline" ]]; then
  lake exe cache get Mathlib.Analysis.Real.Sqrt Mathlib.Data.Finset.Card Mathlib.Data.Finset.Powerset \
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
       Contact399.cost_balanced Contact399.lower_balanced Contact399.finite_balanced Contact399.balanced_cost Contact399.obstruction483 Contact399.balanced_square Contact399.balanced_moment Contact399.square_with_defect Contact399.square_bound_484 Contact399.square_bound_483
       Contact399.geometric_cost Contact399.scaled_square Contact399.obstruction533 Contact399.geometric_square Contact399.square_bound_534
       Trifference.explicit_bound Trifference.four_sqrt_two Contact399.unique_anchored
       Contact399.Blocks.tri Contact399.Blocks.degree Contact399.Blocks.live
       Contact399.Blocks.all_degrees Contact399.upper Contact399.attained
       Contact399.finite_size Trifference.four_sqrt_two_39 Contact399.finite_signed
       Trifference.four_sqrt_two_29 Contact399.budget Contact399.finite_pairs
       Trifference.four_sqrt_two_18 Contact399.shifted Contact399.uniform_saving
       Trifference.four_sqrt_two_all Contact399.trunc_sum_by_size Contact399.truncChoose_eq
       Contact399.truncated_pair_quadratic Contact399.small_support Contact399.small_guards
       Contact399.medium_guards Contact399.below_bad_card Contact399.finite_adaptive_saving
       Contact399.adaptive_tail_coefficients Contact399.adaptive_tail_saving Contact399.adaptive_saving
       Contact399.uniform_ten_point_one Contact399.twenty_from_seventy Trifference.adaptive_linear_saving
       Contact399.transport Contact399.leading_gap Contact399.below
       Contact399.saturation Contact399.slice_count Contact399.arm_injective
       Contact399.slice_plane Contact399.census Contact399.plane_bound
       Contact399.sparse_planes Trifference.explicit_bound_subtract223 Trifference.explicit_bound_subtract256)
{
  echo 'import Solution'; echo 'import Extremal'; echo 'import SizeMoment'; echo 'import Signed'; echo 'import PairBudget'; echo 'import Uniform'; echo 'import TruncatedSaving'; echo 'import Transport'; echo 'import Simplex'; echo 'import Slice'; echo 'import NextRemainder'
  for name in "${names[@]}"; do echo "#print axioms $name"; done
} > "$tmp/Audit.lean"
lean -DwarningAsError=true "$tmp/Audit.lean" | tee "$tmp/log"
for name in "${names[@]}"; do
  python3 - "$name" "$tmp/log" <<'PY'
import re,sys
name,log=sys.argv[1:]
text=open(log).read()
match=re.search(re.escape("'"+name+"'")+r" depends on axioms: \[([^\]]*)\]",text)
assert match is not None or ("'"+name+"' does not depend on any axioms") in text, name
if match:
    assert set(filter(None,map(str.strip,match.group(1).split(',')))) <= {'propext','Classical.choice','Quot.sound'},name
PY
done
export LEAN_NUM_THREADS=1
for m in Base Geometry Conflict Packing Census Projection FiniteBound Solution Alternate Anchored Attainment AllDegrees Extremal SizeMoment Signed PairBudget Uniform TruncatedSaving Transport Simplex Slice SharpDecay Balanced GeometricSquare NextRemainder; do
  leanchecker --verbose "$m"
done
REPLAY
python3 -B -O blocks.py
python3 -B -O shared.py
python3 -B truncated_saving.py
python3 -B -O truncated_saving.py
