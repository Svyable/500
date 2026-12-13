#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
ulimit -s 65536
lean --version
if grep -nwE 'sorry|sorryAx|admit|axiom|native_decide|ofReduceBool|trustCompiler' -- *.lean; then
  exit 1
fi
if [[ "${1:-}" != "--offline" ]]; then
  lake exe cache get Mathlib.Data.Fintype.Pi Mathlib.Data.Fintype.BigOperators \
    Mathlib.Algebra.Order.BigOperators.Group.Finset Mathlib.Algebra.BigOperators.Ring.Finset \
    Mathlib.Algebra.Order.Field.Rat Mathlib.Tactic.Linarith Mathlib.Tactic.Ring \
    Mathlib.Tactic.IntervalCases
fi
lake --wfail build Solution
lake env bash <<'REPLAY'
set -euo pipefail
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
names=(frame_exists Frame.regroup Frame.no_extension fiber at_most_one stability packing
  contact_moment occupancy signed_moment projection lower finite_bound third_order
  square_bound unrestricted half)
{
  echo 'import Solution'
  for name in "${names[@]}"; do echo "#print axioms Contact399.$name"; done
} > "$tmp/Audit.lean"
lean -DwarningAsError=true "$tmp/Audit.lean" | tee "$tmp/report"
for name in "${names[@]}"; do
  grep -Fxq "'Contact399.$name' depends on axioms: [propext, Classical.choice, Quot.sound]" "$tmp/report"
done
export LEAN_NUM_THREADS=1
for m in Base Geometry Conflict Packing Census Projection Solution; do
  leanchecker --verbose "$m"
done
echo "Replayed all seven Lean modules"
REPLAY
python3 replay.py
