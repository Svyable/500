#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
ulimit -s 65536
lean --version
if grep -nE '\b(sorry|admit|sorryAx|axiom|native_decide|ofReduceBool|trustCompiler)\b' \
  Base.lean Geometry.lean Conflict.lean Packing.lean Census.lean Projection.lean FiniteBound.lean Solution.lean Alternate.lean Anchored.lean Attainment.lean AllDegrees.lean Extremal.lean SizeMoment.lean ShortenedMoment.lean; then
  exit 1
fi
if [[ "${1:-}" != "--offline" ]]; then
  lake exe cache get Mathlib.Analysis.Real.Sqrt Mathlib.Data.Finset.Card Mathlib.Data.Finset.Powerset \
    Mathlib.Data.Fintype.Pi Mathlib.Data.Fintype.BigOperators \
    Mathlib.Algebra.Order.BigOperators.Group.Finset Mathlib.Algebra.BigOperators.Ring.Finset Mathlib.Algebra.BigOperators.Group.Finset.Piecewise \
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
       Contact399.finite_size Trifference.four_sqrt_two_39 Contact399.prescribed_masks Contact399.fiber_cap
       Contact399.coll_fiber_sum Contact399.coll_shortened_cap Contact399.sum_by_size Contact399.shortened_quadratic
       Contact399.middle_guards Contact399.strict_shortened Trifference.four_sqrt_two_23 Trifference.four_sqrt_two_all)
{
  echo 'import Solution'; echo 'import Extremal'; echo 'import SizeMoment'; echo 'import ShortenedMoment'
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
    assert set(map(str.strip,match.group(1).split(','))) <= {'propext','Classical.choice','Quot.sound'},name
PY
done
export LEAN_NUM_THREADS=1
for m in Base Geometry Conflict Packing Census Projection FiniteBound Solution Alternate Anchored Attainment AllDegrees Extremal SizeMoment ShortenedMoment; do
  leanchecker --verbose "$m"
done
REPLAY
python3 -B -O blocks.py
python3 -B -O shared.py
python3 -B shortened.py
python3 -B -O shortened.py
