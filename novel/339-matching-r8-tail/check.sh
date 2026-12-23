#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
export PATH="$HOME/.elan/bin:$PATH"
if grep -nE '\b(sorry|admit|native_decide|axiom)\b' Tail.lean Verifier.lean; then exit 1; fi
audit=$(mktemp); trap 'rm -f "$audit"' EXIT
lean +leanprover/lean4:v4.36.0 -DwarningAsError=true Tail.lean | tee "$audit"
for name in target_arithmetic pattern_counts scaled_target_h5 slack_step dual_bound_step pair_not_both_large matching_not_all_large scaled_full_bound cert_conclusion; do
  grep -E "'ProofAtlas500.MatchingR8Tail.$name' (does not depend on any axioms|depends on axioms: \[(propext|Classical.choice|Quot.sound)(, (propext|Classical.choice|Quot.sound))*\])" "$audit" >/dev/null
  echo "axioms ok: $name"
done
# Verifier soundness: shifting/threshold/pair/matching rows + certificate lemma
vaudit=$(mktemp); trap 'rm -f "$audit" "$vaudit"' EXIT
lean +leanprover/lean4:v4.36.0 -DwarningAsError=true Verifier.lean | tee "$vaudit"
tr '\n' ' ' < "$vaudit" > "$vaudit.one"
for name in shift_valid threshold_valid pair_valid matching_valid row_sum_le certificate_lemma checker_bound scaled_full_bound star_no_three ctrl_pair_row_valid ctrl_pair_row_invalid ctrl_threshold_boundary canonical_pair_validRow_comp canonical_pair_valid_comp beta_comp_valid pair_row_of_comp_support compList_length compSeq_coverage sum_E_eq_sum_All family_bound_of_complete ctrl_compSeq_beta ctrl_canonical_invalid ctrl_alpha_lt_beta mem_combos combos_nodup mem_allEdges_iff allEdges_nodup mem_eEdges_iff eEdges_nodup pair_row_support_eEdges family_bound_concrete ctrl_tau_mem_all_not_e ctrl_ctrlC_mem_eEdges ctrl_invalid_not_mem acoef_shiftPath diamond_acoef diamond_bound_invariant shiftPath_valid pair_star ctrl_diamond gswap_gswap gvalid_gswap gcompress_noThree gcompress_size gcompress_potential_lt gexists_nontrivial_of_not_shifted gshifted_maximizer gbound_of_shifted_bound gmatching_bound_general_r shifted_maximizer_r8 family_bound_concrete_unshifted storedRow_valid_support family_bound_stored_unshifted ctrl_stored_boundary ctrl_dropped_row ctrl_stored_pair_threshold_rejected ctrl_gswap_fixed_both ctrl_gswap_fixed_neither ctrl_gctrlF_no_three ctrl_arbitrary_swap_creates_matching ctrl_gcompress_preserves sparseFun_eq_denseA slackBound_sparseFun_eq_denseA applyTerms_of_not_mem sparseFun_eq_zero_of_not_mem edgeDecidableEq coeff_eq_termSum acoef_eq_denseA boundExpr_eq_sparseBoundExpr sparse_touches_le ctrl_positive_duplicate ctrl_dropped_term_falsifier ctrl_sparse_census storedOK_of_storedOKB storedOK_of_packedRowOKB storedOK_chunk slackBound_append storedOKProbeChunk_ok storedOKProbeChunk_census ctrl_packed_chunk_mutated_rejected decodeSingleNat_encodePackedRow storedOK_of_singleNatRowOKB storedOK_singleNat_chunk storedOKProbeChunkSingle_ok storedOKProbeChunkSingle_census ctrl_single_chunk_mutated_rejected; do
  grep -E "'ProofAtlas500.MatchingR8Verifier.$name' (does not depend on any axioms|depends on axioms: \[ *(propext|Classical.choice|Quot.sound)(, *(propext|Classical.choice|Quot.sound))* *\])" "$vaudit.one" >/dev/null
  echo "axioms ok: Verifier.$name"
done
python3 -O check_shift.py
python3 check_shift.py >/dev/null && echo "plain python3 shift check ok"
python3 -O check_enum.py
python3 check_enum.py >/dev/null && echo "plain python3 enum check ok"
python3 -O check_mech.py
python3 check_mech.py >/dev/null && echo "plain python3 mech check ok"
python3 -O check_compose.py
python3 check_compose.py >/dev/null && echo "plain python3 compose check ok"
python3 -O check_sparse_fold.py
python3 check_sparse_fold.py >/dev/null && echo "plain python3 sparse-fold check ok"
python3 -O pack_single_nat_probe.py
python3 pack_single_nat_probe.py >/dev/null && echo "plain python3 single-nat pack check ok"
python3 -O pack_storedok_probe.py
python3 pack_storedok_probe.py >/dev/null && echo "plain python3 storedok-probe pack check ok"
python3 -O pack_storedok_chunks.py
python3 pack_storedok_chunks.py >/dev/null && echo "plain python3 storedok-chunks pack check ok"
python3 -O check_beta.py
python3 check_beta.py >/dev/null && echo "plain python3 beta check ok"
python3 -O check.py
python3 check.py >/dev/null && echo "plain python3 check ok"
# Full (8,25) dual certificate: exact C++ checker + falsifiers
tmp=$(mktemp -d); trap 'rm -rf "$tmp" "$audit" "$vaudit"' EXIT
g++ -O3 -o "$tmp/check_full" check_full.cpp
gzip -dc cert_full.bin.gz > "$tmp/cert_full.bin"
"$tmp/check_full" "$tmp/cert_full.bin"
if "$tmp/check_full" "$tmp/cert_full.bin" 591261; then
  echo "falsifier ACCEPTED: bound 591261" >&2; exit 1
else
  echo "falsifier rejected: bound 591261"
fi
head -c 1000000 "$tmp/cert_full.bin" > "$tmp/truncated.bin"
if "$tmp/check_full" "$tmp/truncated.bin"; then
  echo "falsifier ACCEPTED: truncated certificate" >&2; exit 1
else
  echo "falsifier rejected: truncated certificate"
fi
python3 - "$tmp/cert_full.bin" "$tmp/corrupt.bin" <<'PY'
import sys
data = bytearray(open(sys.argv[1], 'rb').read())
data[0] ^= 0xFF  # corrupt magic
open(sys.argv[2], 'wb').write(data)
PY
if "$tmp/check_full" "$tmp/corrupt.bin"; then
  echo "falsifier ACCEPTED: corrupt magic" >&2; exit 1
else
  echo "falsifier rejected: corrupt magic"
fi
echo "ALL CHECKS PASS"
