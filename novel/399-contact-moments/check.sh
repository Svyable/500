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
    Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset Mathlib.Algebra.Order.Field.Rat Mathlib.Tactic.Linarith Mathlib.Tactic.Ring \
    Mathlib.Tactic.IntervalCases Mathlib.Data.ZMod.Basic
fi
lake --wfail build Solution
lake env bash <<'REPLAY'
set -euo pipefail
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
names=(frame_exists Frame.regroup Frame.no_extension fiber at_most_one stability packing
  contact_moment occupancy signed_moment projection lower finite_bound third_order
  square_bound unrestricted half retained tails window_sum localization middle_core
  core_or_small focus strict_iff inclusion thin alteration random_pool Margins.reserve
  Margins.thinning_budget Margins.lower_transfer Construction.pair_count
  Construction.triple_count Construction.separated_lower invert_box transform balance
  shorten trim first_failure regular_iff regular_strict split_cap Construction.pool_ceiling
  Construction.pool_gap Construction.no_balance lower_obstruction Margins.conditional_obstruction
  partner_count isolate private_fiber matched disjoint_intervals cover Live.frequent gain_drop
  maximize Optimal.vertex Optimal.mask Optimal.loss Optimal.size Optimal.branch Optimal.matching
  rich_failure rich_iff rich_strict isolated_face face_count census_fifth face_bound many_faces
  sparse_improvement Live.pin prescribed_matching finite_dichotomy TwoHit.no_triangle TwoHit.rigid_path
  TwoHit.no_square TwoHit.sharp
  tilted_box weightXZ_eq weightXZ_cap MaskTail.split_sum MaskTail.moment MaskTail.incompatible
  MaskTail.tail Rival.move Rival.escape Rival.tariff Rival.tail unused_pin total_toll total_fee remaining
  many_options mobile Unused.disjoint extension rotate fan Fan.no_repeat pattern_fans mobile_iff mobile_strict
  Linear.spaced Linear.far Linear.tri Linear.space_grow Linear.card_grow Linear.band_grow
  Linear.tilt_sum Linear.bad_count Linear.rejected Linear.initial Linear.exact_count Linear.balanced
  Linear.repair Linear.improve Linear.extend Linear.clear Linear.complete Linear.pad_weight
  Linear.middle_space Linear.paired_spaces Linear.link_middle Linear.link_size Linear.kernel_size
  Linear.reflection Linear.reflect_count Linear.center_pin Linear.unique_mask Linear.is_matched
  Linear.spread Linear.rare Linear.sparse Linear.pinned_link Linear.common Linear.too_rare Linear.coexistence)
{
  echo 'import Coexistence'
  for name in "${names[@]}"; do echo "#print axioms Contact399.$name"; done
} > "$tmp/Audit.lean"
lean -DwarningAsError=true "$tmp/Audit.lean" | tee "$tmp/report"
for name in "${names[@]}"; do
  expected='[propext, Classical.choice, Quot.sound]'
  if [[ "$name" == Linear.clear ]]; then expected='[propext]'; fi
  grep -Fxq "'Contact399.$name' depends on axioms: $expected" "$tmp/report"
done
export LEAN_NUM_THREADS=1
for m in Base Geometry Conflict Packing Census Projection Solution Window Shell Puncture Reduction Alteration LowerRate Construction Balance Regular Ceiling Rates Isolate Premium Network Branching Rich Faces Pinning Cycles Tilt MaskTail Rival Fresh Rotation Linear Generators Strength Padding Reflections Overlap Coexistence; do
  leanchecker --verbose "$m"
done
echo "Replayed all 38 Lean modules"
REPLAY
python3 replay.py
