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
lake env lean "$here/PrimeRigidity.lean" 2>&1 | tee "$log"
python3 - "$log" <<'PY'
import re,sys
from pathlib import Path
log=Path(sys.argv[1]).read_text()
names=["shift_sum_frobenius","prime_dilated_sum","sum_binary_extreme","prime_dilated_equal","prime_difference_period","prime_stride_period","prime_residue_necessary","block_cover_of_residues","prime_tile_iff","prime_tile_level","nonperiod_stride","period_collapse_prime","larger_prime_power_quotient","common_prime_level_eq","level_block_cover","common_prime_family_iff","pairwise_prime_family_iff","uniqueCover_indicator","binaryCover_unique","prime_set_tile_iff","common_prime_set_family_iff"]
allowed={"propext","Classical.choice","Quot.sound"}
assert "declaration uses 'sorry'" not in log
for n in names:
    q="Atlas426.Prime."+n
    m=re.search(r"'"+re.escape(q)+r"' depends on axioms:\s*\[([^\]]*)\]",log)
    assert m, f"missing report: {q}"
    axs={x.strip() for x in m.group(1).split(",") if x.strip()}
    assert axs <= allowed,(q,axs)
    print(f"PASS {q}: {sorted(axs)}")
print("ATLAS426_PRIME_RIGIDITY_PASS")
PY
