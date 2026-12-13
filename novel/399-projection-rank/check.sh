#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
export LEAN_NUM_THREADS=1
ulimit -s 65536
lean --version | grep -F 'version 4.36.0,'
if grep -nE '\b(sorry|admit|native_decide|axiom|sorryAx|ofReduceBool|trustCompiler|unsafe)\b' *.lean; then
  exit 1
fi
if [[ "${1:-}" != --prepared ]]; then
  MATHLIB_NO_CACHE_ON_UPDATE=1 lake update
  lake exe cache get Mathlib.Data.ZMod.Basic Mathlib.Data.Fintype.Pi Mathlib.Data.Fintype.Prod \
    Mathlib.Tactic.IntervalCases Mathlib.Algebra.BigOperators.Ring.Finset \
    Mathlib.Algebra.Order.BigOperators.Group.Finset Mathlib.Tactic.Linarith Mathlib.Tactic.Ring \
    Mathlib.Data.Fintype.BigOperators Mathlib.Tactic.FieldSimp Mathlib.Tactic.Positivity
  exec lake env bash check.sh --prepared
fi
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
export LEAN_PATH="$work:${LEAN_PATH:-}"
for module in Projection Lower Rate Boxes Fans Core Pressure Repeat Counterexample Spectrum Diversity Split Sharp Greedy Saturation Select Network Safe Bands Collective Uniform Common PrivateBlocks Tags Recurrence Fixed Branching Latin Shared Partition BoxWall; do
  lean -DwarningAsError=true -o "$work/$module.olean" "$module.lean" | tee -a "$work/log"
done
for name in anchor_bound expurgate volume projection degree charged exact_support distance \
    lower rate_transfer same_rate entropy_test far_iff beats_iff \
    extra_count triangle_bits partial_packing rare_bound collision many peel \
    discard fans_everywhere core_bound pressure_iff strict_pressure_iff \
    repeat_set repeated sparse_bound sparse_beats Example400.witness \
    same_set box_fiber exceptional diversity_bound deficient_beats split_word \
    optimum_two fiber_upper fiber_sharp supply saturation \
    Network.select Network.minimal Network.large_good Network.all_gaps Network.ban_size \
    Network.find_triple Network.force Network.collective Network.uniform Network.network_iff \
    Network.strict_network_iff Network.common_closed Network.simultaneous \
    Network.forced_size Network.invariant Network.sustained Network.walk \
    Network.fixed_star Network.many_starts \
    Network.Model.shared_anchor Network.Model.shared_pools Network.disjoint_arms \
    Network.partition Network.rich_star Network.distinct_pools \
    BoxWall.box_no_triple BoxWall.box_card BoxWall.box_inter_card \
    BoxWall.fractional_incidence BoxWall.box_constraints_wall; do
  grep -Fxq "'ProofAtlas500.Trifference.$name' depends on axioms: [propext, Classical.choice, Quot.sound]" "$work/log"
done
echo 'All 72 standard-axiom checks passed'
for module in Projection Lower Rate Boxes Fans Core Pressure Repeat Counterexample Spectrum Diversity Split Sharp Greedy Saturation Select Network Safe Bands Collective Uniform Common PrivateBlocks Tags Recurrence Fixed Branching Latin Shared Partition BoxWall; do
  leanchecker --verbose "$module"
done
python3 -O test.py
python3 -O check_box.py
