#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
ulimit -s 65536
here=$PWD
out=$(mktemp -d)
trap 'rm -rf "$out"' EXIT
cd ../476-three-marks
export ELAN_TOOLCHAIN="$(cat lean-toolchain)"
export MATHLIB_NO_CACHE_ON_UPDATE=1
lean --version | grep -F 'version 4.36.0'
bin="$(lean --print-prefix)/bin"
lake exe cache get Mathlib.RingTheory.LocalRing.ResidueField.Basic Mathlib.LinearAlgebra.Matrix.Transvection Mathlib.LinearAlgebra.Matrix.NonsingularInverse Mathlib.LinearAlgebra.FiniteDimensional.Lemmas \
  Mathlib.Algebra.BigOperators.Fin Mathlib.FieldTheory.Finite.Basic Mathlib.GroupTheory.Perm.Option \
  Mathlib.LinearAlgebra.Matrix.Circulant Mathlib.Tactic.Ring Mathlib.Tactic.LinearCombination Mathlib.Tactic.Linarith Mathlib.Tactic.FinCases Mathlib.Algebra.CharP.Lemmas Mathlib.Data.Nat.Prime.Factorial Mathlib.Combinatorics.Derangements.Finite Mathlib.LinearAlgebra.Basis.VectorSpace Mathlib.Data.Fin.VecNotation Mathlib.Data.Fintype.Perm
test "$(git -C .lake/packages/mathlib rev-parse HEAD)" = fc4f59e577feb1a4956671bc04ac18aaaf8cd842
export LEAN_PATH="$out:$(lake env printenv LEAN_PATH)"
cp Transfer.lean Marks.lean Freeze.lean "$here"/*.lean "$out"
cd "$out"
if grep -nE '\b(sorry|admit|axiom|native_decide|sorryAx|unsafe)\b' *.lean; then exit 1; fi
mods=(RingRota Three Cubes VetoThree Flexible Menu Arc Threshold Transfer Marks Freeze Circulant Sieve Latin Switch Fixed Normal Marginals Diagonal Form Derivative Mass Values Contraction Score Projectors Rota Strategy TwoSlots TwoCounts TwoMoment Binary Opening Immediate TripleSlots TripleCount Classes Colors Collect Evaluate Ordered Conflict NoLookahead OrderFour MoveFour EveryOdd Cancellation SecondVeto RingPrime Marked RawMoment Sparse Axis Collapse Slices LocalPacket ManyVeto FlatVeto FlatParity Quadratic Intercalate AllQuadratic DoubleSlice Cubic Split Frequency FlatSquare Spread RowCost Light Patch PatchWeights PatchBridge PatchCount SignBreak CubicSign Count CountFormula Layer Fibers Polar Vanish Adaptive Online TwoImages MarkedBound Enhanced BinaryCounts HighDegree BalancedGain RareGain SecondGain SecondCeiling RepeatedFour FourIdentity FourStar FourNine Ternary FourProject FourOrders CoupleWeight MassFour LatinReply StarAlgebra StarNorm MovingCount StarReplies CharThree RankFourFC RingAdaptive)
names=(PrimeRota.Rings.menu_iff PrimeRota.Rings.offline_veto_iff PrimeRota.Rings.options_iff PrimeRota.Three.three_fail PrimeRota.Three.flexible PrimeRota.Three.four PrimeRota.Rings.rank3_online PrimeRota.Rings.rank3_veto PrimeRota.Rings.two_cells PrimeRota.Rings.online_iff PrimeRota.Rings.offline_iff PrimeRota.Rings.prime_online PrimeRota.Rings.prime_offline PrimeRota.minor PrimeRota.complete_sum PrimeRota.red_ne PrimeRota.Site.contract ThreeMarks.Triangle.score_ne PrimeRota.matrix_rota PrimeRota.Three.rank_three PrimeRota.rota PrimeRota.prime_add_one PrimeRota.online PrimeRota.Two.second PrimeRota.Two.rigidity PrimeRota.Two.available PrimeRota.Two.no_lookahead PrimeRota.Cancellation.exists_nonzero_avoiding PrimeRota.Cancellation.exists_nonzero_on_both_sides PrimeRota.Cancellation.exists_two_nonzero PrimeRota.Cancellation.exists_second_in_slice PrimeRota.Cancellation.exists_four_of_zero_slices PrimeRota.Two.sum_couple PrimeRota.Two.grid_unmarked_zero PrimeRota.Two.choose_second_avoiding PrimeRota.Two.no_lookahead_after_second_veto PrimeRota.Two.two_slots PrimeRota.Two.collapse PrimeRota.Two.many_scores PrimeRota.Two.no_lookahead_many_vetoes PrimeRota.Two.missing_one PrimeRota.Two.missing_two_inclusive PrimeRota.Two.flat_slice PrimeRota.Two.small_flat_support_rigidity PrimeRota.Two.flat_nonsign_scores PrimeRota.Two.flat_many_scores PrimeRota.Two.quarter_fiber_large PrimeRota.Two.sign_fiber_count PrimeRota.Two.flat_sign_impossible_mod4 PrimeRota.Two.flat_mod4_scores PrimeRota.Two.veto_from_score_bound PrimeRota.Two.no_lookahead_flat_vetoes PrimeRota.Two.no_lookahead_flat_mod4_vetoes PrimeRota.Two.quadratic_scores PrimeRota.Two.quadratic_veto PrimeRota.Two.four_veto PrimeRota.Two.balanced_pair_scores PrimeRota.Two.intercalate_sum PrimeRota.Two.unpin PrimeRota.Two.swap_balance PrimeRota.Two.veto_of_intercalate PrimeRota.Switch.Frame.three_patterns PrimeRota.Switch.Frame.twice PrimeRota.Two.intercalate PrimeRota.Two.swap_integer PrimeRota.Two.all_quadratic_veto PrimeRota.Two.quadratic_winners PrimeRota.Two.sum_marked_two PrimeRota.Two.four_in_fiber PrimeRota.Two.missing_two_from_double PrimeRota.Two.sign_g_symm PrimeRota.Two.flat_double_slice PrimeRota.Two.sign_at_most_one_blank PrimeRota.Two.flat_twice_scores PrimeRota.Two.no_lookahead_flat_twice_vetoes PrimeRota.Two.flat_sign_cancel_scores PrimeRota.Two.flat_sign_pair_scores PrimeRota.Two.flat_sign_four_scores PrimeRota.Two.cubic_sign_scores PrimeRota.Two.cubic_sign_veto PrimeRota.Two.signed_quarter PrimeRota.Two.triple_hit PrimeRota.Two.cubic_scores PrimeRota.Two.ordered_scores PrimeRota.Two.signed_flat_veto PrimeRota.Two.crossed_scores PrimeRota.Two.flat_four_scores PrimeRota.Two.flat_four_veto PrimeRota.Two.corner_scores PrimeRota.Two.flat_square_scores PrimeRota.Two.flat_square_veto PrimeRota.Six.core_impossible PrimeRota.Six.four_needed PrimeRota.Two.defect_bound PrimeRota.Two.force_positive PrimeRota.Two.sign_square PrimeRota.Two.nonsign_square PrimeRota.Two.flat_quadratic_scores PrimeRota.Two.flat_quadratic_veto PrimeRota.Two.spread_scores PrimeRota.Two.zero_block_scores PrimeRota.Two.transition_veto PrimeRota.Two.plus_scores PrimeRota.Two.vertex_cost PrimeRota.Two.row_cost PrimeRota.Two.light_lines PrimeRota.Two.light_pair PrimeRota.Two.light_rigidity PrimeRota.Two.spread_veto PrimeRota.Two.patch_formula PrimeRota.Two.patch_base PrimeRota.Two.patch_sign PrimeRota.Two.patch_flat PrimeRota.Two.patch_corner PrimeRota.Two.patch_double PrimeRota.Two.patch_weights PrimeRota.Two.patch_of_absence PrimeRota.Two.patch_scores PrimeRota.Two.forced_base PrimeRota.Two.sign_break_scores PrimeRota.Two.sign_break_veto PrimeRota.Two.local_packet_of_absent_triple PrimeRota.Two.three_absences Branching.count Branching.vanish Branching.polar Branching.layer_add Branching.local_swap Branching.many Branching.avoid Branching.play Branching.after_first Branching.all_rounds Branching.triples Branching.cover Branching.marked_bound Branching.scores Branching.enhanced_second Branching.enhanced_four PrimeRota.Rings.veto_game_map PrimeRota.Rings.veto_iff PrimeRota.Rings.field_profile PrimeRota.Rings.prime_veto_iff Branching.binary_counts Branching.extra_degree Branching.balanced_gain Branching.rare_gain Branching.second_scores Branching.avoid_second Branching.resilient_winners Branching.resilient_wins Branching.second_winners Branching.different Branching.repeated_ceiling Branching.four_ceiling Branching.repeated_nine Branching.repeated_four_exact Branching.eight_or_star Branching.no_star_ternary Branching.nine_or_star Branching.scores_eight_or_star Branching.ternary_scores Branching.ternary_winners Branching.ternary_optimal Branching.ternary_online_optimal Branching.nine_or_star_char_three Branching.scores_nine_or_star Branching.Four.orders_apply Branching.Four.couple_weight Branching.Four.mass_four Branching.Four.mass_four_any Branching.Four.derangement_score Branching.Four.framed_score Branching.Four.normalized_star Branching.Four.star_normalize Branching.Four.moving_ne_zero Branching.Four.moving_count Branching.Four.star_reply Branching.Four.star_eighteen Branching.char_three_scores Branching.char_three_winners Branching.char_three_adaptive_optimal Branching.char_three_optimal Branching.rank_four_fc)
arithmetic=(Branching.quota_formula Branching.quota_two Branching.gain_formula Branching.strict_gain Branching.beats_quadratic Branching.Four.star_polynomial)
for m in "${mods[@]}"; do
  echo "Checking $m"
  lean -s65536 -DwarningAsError=true -o "$m.olean" "$m.lean" | tee -a log
done
for m in "${mods[@]}"; do "$bin/leanchecker" "$m"; done
for n in "${names[@]}"; do
  grep -Fqx "'$n' depends on axioms: [propext, Classical.choice, Quot.sound]" log
done
for n in "${arithmetic[@]}"; do
  grep -Fqx "'$n' depends on axioms: [propext, Quot.sound]" log
done
names+=("${arithmetic[@]}")
"$bin/leanexport" "${mods[@]}" -- "${names[@]}" > terms.jsonl
"$bin/leanchecker" --from-export terms.jsonl
"$bin/lean4lean" --import terms.jsonl
python3 "$here/check_intercalate.py"
python3 "$here/four_audit.py"
python3 -O "$here/four_audit.py"
echo "All Rota checks passed"
