#!/usr/bin/env bash
set -euo pipefail
here="$(cd "$(dirname "$0")" && pwd)"
mathlib="$(cd "${1:?pass pinned mathlib checkout}" && pwd)"
test "$(git -C "$mathlib" rev-parse HEAD)" = "0df444a360eaa60ab8c11dca51a86af692955474"
git -C "$mathlib" diff --exit-code
git -C "$mathlib" diff --cached --exit-code
test "$(cat "$mathlib/lean-toolchain")" = "leanprover/lean4:v4.33.1"
cd "$mathlib"
unset LEAN_PATH
lake env lean --version
log="$(mktemp)"
trap 'rm -f "$log"' EXIT
lake env lean "$here/PhaseTransport.lean" 2>&1 | tee "$log"
python3 - "$log" <<'PY'
import re, sys
from pathlib import Path
log = Path(sys.argv[1]).read_text()
names = ["singleFlip_eq", "sparse_phase_zero", "all_phase_zero",
         "sparse_iff_all_phases", "strideCover_iff",
         "singleton_cover_forces_all", "singleton_cover_univ",
         "pair_cover_even", "incompatible_complements", "fiberwise_not_common",
         "sparse_choices_iff_all", "sparse_linear_tests_iff", "pairCover_iff_flip", "doubled_gap_obstruction", "pair_two_tiles", "equal_size_fibers_not_common", "sparse_convolution_tests_iff", "nonnegative_convolution_boolean", "sparse_boolean_phase_family",
         "flip_multiples", "common_gap_odd_quotients", "odd_multiple_cover", "common_two_point_complement_iff", "common_gap_multiplier_parity", "positive_gap_power_two", "common_gap_power_two_eq", "common_gap_family_iff", "pairwise_gap_family_iff"]
allowed = {"propext", "Classical.choice", "Quot.sound"}
assert "declaration uses 'sorry'" not in log
for n in names:
    q = "Atlas426.Phases." + n
    m = re.search(r"'" + re.escape(q) + r"' depends on axioms:\s*\[([^\]]*)\]", log)
    assert m, f"missing report: {q}"
    axioms = {x.strip() for x in m.group(1).split(",") if x.strip()}
    assert axioms <= allowed, (q, axioms)
    print(f"PASS {q}: {sorted(axioms)}")
print("ATLAS426_PHASE_TRANSPORT_PASS")
PY
