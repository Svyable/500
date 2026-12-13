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
lake env lean -DwarningAsError=true "$here/PrimePower.lean" 2>&1 | tee "$log"
python3 - "$log" <<'PY'
import re,sys
from pathlib import Path
log=Path(sys.argv[1]).read_text()
names=["shift_sum_frobenius_iterate","power_dilated_sum","four_point_cover","four_point_not_period_four","branch_lift","skip_lift","digit_shape_cover","digit_family_common","shift_sum_frobenius","fourMask_binary","interval_separated","interval_step","interval_multiples","interval_residue","skip_to_intervals","skip_residue_necessary","branch_descend","skip_descend","digit_shape_iff","digit_family_recognition"]
allowed={"propext","Classical.choice","Quot.sound"}
assert "declaration uses 'sorry'" not in log
for n in names:
    q="Atlas426.Power."+n
    m=re.search(r"'"+re.escape(q)+r"' depends on axioms:\s*\[([^\]]*)\]",log)
    if not m:
        assert f"'{q}' does not depend on any axioms" in log, f"missing report: {q}"
        axs=set()
    else:
        axs={x.strip() for x in m.group(1).split(",") if x.strip()}
    assert axs <= allowed,(q,axs)
    print(f"PASS {q}: {sorted(axs)}")
print("ATLAS426_PRIME_POWER_PASS")
PY
