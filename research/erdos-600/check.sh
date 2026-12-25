#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
python3 controls.py
python3 -O controls.py
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
cp ./*.lean lean-toolchain "$work/"
cd "$work"
export LEAN_PATH=.
lean --version | grep -F 'version 4.19.0'
if grep -En '\b(sorry|sorryAx|admit|native_decide|axiom)\b' Packing.lean Clone.lean Count.lean Tensor.lean Gap.lean Ladder.lean Grid.lean Above.lean ResidueFour.lean OddPage.lean Seventeen.lean; then exit 1; fi
for part in Packing Clone Count Tensor Gap Ladder Grid Above ResidueFour OddPage Seventeen; do
  lean -DwarningAsError=true -o "$part.olean" "$part.lean" | tee -a audit
done
python3 - <<'PY'
import re, pathlib
log = pathlib.Path('audit').read_text()
for name in 'simultaneous clone_books window unbounded_gaps clone_count recurrence tensor_step graph_gaps gap_or_density gap_of_sparse inverse_step degree_step two_step_density even_density jump_recovery three_density offset_density jump_shadow pair_growth heavy_edge half_cost Prism.prism_graph quarter_upper Lower.quarter_lower quarter_limit jump_deficit small_exact Grid.grid Lower.retained Lower.uniform_pages grid_upper grid_exact Lower.rectangle Prism.far edit_failure Lower.regular Lower.classify Lower.even_cap Lower.strict_odd sharp_six gain_classification gain_deficit gain_equality gain_quarter_equality gain_sharp above_quarter_deficit above_quarter_wall WeightedTemplate.realize WeightedTemplate.score_affine ResidueFour.page_coefficients ResidueFour.edge_coefficients ResidueFour.witness residue_four_exact Lower.triangle_slack_eq Lower.retained_with_four_degree Lower.retained_with_degree Lower.arcs_even OddPage.degree_defect_identity OddPage.odd_degree_four_budget OddPage.odd_degree_page_budget OddPage.odd_arc_envelope OddPage.eleven_cap_two OddPage.five_cap_one OddPage.seventeen_edges OddPage.twentythree_edges OddPage.seventeen_variance OddPage.seventeen_four_variance OddPage.twentythree_four_variance quarter_five_exact quarter_eleven_exact Seventeen.triangle_degree_eq Seventeen.triangle_cap Seventeen.graph_profile Seventeen.mantel Seventeen.high_free Seventeen.heavy_pair_page Seventeen.cut_balance Seventeen.high_mantel Seventeen.no_three_sevens Seventeen.no_elevens Seventeen.no_small_tens Seventeen.local_cross_pages Seventeen.perfect_degree Seventeen.perfect_high_degree Lower.loss_covers_missing Lower.triangle_binary_charge Seventeen.same_mass_bound Seventeen.seventeen_page_floor Seventeen.perfect_core_shape Seventeen.perfect_high_edge_pages Seventeen.indep_dom_missing Seventeen.crown_partition Seventeen.crown_signature Seventeen.no_perfect_profile Seventeen.loss_ge_cross Seventeen.mixed_ten_loss Seventeen.no_mixed_six Seventeen.no_single_seven Seventeen.no_three_tens Seventeen.near_bipartite Seventeen.near_core_support Seventeen.no_twelve_nines Seventeen.no_mixed_four Seventeen.seventeen_no_realized quarter_seventeen_exact'.split():
    match = re.search(r"'Erdos600\." + name + r"' depends on axioms: \[([^\]]*)\]", log)
    if not match or set(match[1].split(', ')) - {'propext', 'Quot.sound', 'Classical.choice'}:
        raise SystemExit('Missing or unexpected dependencies for ' + name)
PY
lean -DwarningAsError=true --run Replay.lean
