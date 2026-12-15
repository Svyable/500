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
lake env lean "$here/TripleRigidity.lean" 2>&1 | tee "$log"
python3 - "$log" <<'PY'
import re,sys
from pathlib import Path
log=Path(sys.argv[1]).read_text()
names=["triple_periods","period_gcd_scaled","shift_reduce","distinct_shifts","triple_gcd_residues","triple_block_cover","triple_cover_iff","triple_set_cover_iff","positive_power_three","period_collapse_three","larger_three_power_quotient","triple_has_level","nonperiod_gap","common_triple_level_eq","level_block_cover","common_triple_family_iff","pairwise_triple_family_iff","common_triple_set_family_iff","pairwise_triple_set_family_iff","complete_residue_example","missing_residue_example","incompatible_level_example"]
allowed={"propext","Classical.choice","Quot.sound"}
assert "declaration uses 'sorry'" not in log
for n in names:
    q="Atlas426.Triples."+n
    m=re.search(r"'"+re.escape(q)+r"' depends on axioms:\s*\[([^\]]*)\]",log)
    assert m, f"missing report: {q}"
    axioms={x.strip() for x in m.group(1).split(",") if x.strip()}
    assert axioms <= allowed,(q,axioms)
    print(f"PASS {q}: {sorted(axioms)}")
print("ATLAS426_TRIPLE_RIGIDITY_PASS")
PY
