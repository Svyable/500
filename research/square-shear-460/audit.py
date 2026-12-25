from pathlib import Path
import re
source = Path("SquareShear.lean").read_text()
if re.search(r"\b(sorry|admit|native_decide)\b|^\s*axiom\s+", source, re.M):
    raise SystemExit("admission or custom axiom")
log = Path("audit.log").read_text()
allowed = {"propext", "Classical.choice", "Quot.sound"}
for name in ("square_mod_shear", "square_div_shear", "remainder_eq_shear", "shear_gap", "layer_charge", "shear_layer_charge", "wheel_forces_offset_gt", "quotient_control", "zero_shear", "invsqrt_prefix_le", "invsq_prefix_le", "rank_layer_row_le", "rank_layer_collapse", "sparse_invsqrt_le", "rank_layer_sparse_row_le", "invsq_shifted_tail_le", "rank_layer_sparse_collapse", "actualOffset_eq_shear", "shear_distance_gap", "actual_rank_gap", "actual_prime_layer_card", "actual_nonfirst_prime_tariff", "actualRank_strict", "actual_nonfirst_sum_le", "prime_population_ratio_tendsto_zero", "actual_nonfirst_sum_tendsto_zero", "actual_nonfirst_pool_sum_le", "actual_nonfirst_pool_sum_tendsto_zero", "integer_nonfirst_sum_tendsto_zero", "actualLayer_mono", "integerRank_pos_iff_predecessor", "predecessor_layer_iff_shear", "first_integer_root_condition", "zero_root_control", "first_integer_root_iff_offset_lt", "first_root_of_unbalanced", "nonfirst_forces_balance", "exists_large_square_residue_prime", "exists_distinct_residue_primes", "arbitrary_first_root_remainders", "arbitrary_first_root_remainders_with_height", "arbitrary_prime_first_root_pool"):
    full = "Svyable.SquareShear." + name
    hits = re.findall(r"'" + re.escape(full) + r"' depends on axioms:\s*\[([^\]]*)\]", log)
    none = ("'" + full + "' does not depend on any axioms") in log
    if len(hits) + int(none) != 1:
        raise SystemExit("missing/duplicate " + full)
    axioms = {x.strip() for x in hits[0].split(",") if x.strip()} if hits else set()
    if not axioms <= allowed:
        raise SystemExit("unexpected " + str(axioms - allowed))
    print("AXIOM AUDIT PASS", full, sorted(axioms))
