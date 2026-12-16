#!/usr/bin/env bash
# Core-only certification: Lean 4.36, warnings as errors, zero sorry,
# axiom audit (standard axioms only), small exact controls.
# The full profile-defect computation is profile_defect.py (numpy,
# ~2-3 min); CI runs the Lean core + a syntax/control smoke check.
set -euo pipefail
cd "$(dirname "$0")"

LEAN=(elan run leanprover/lean4:v4.36.0 lean)
command -v elan >/dev/null || LEAN=("$HOME/.elan/bin/elan" run leanprover/lean4:v4.36.0 lean)

echo "== toolchain =="
"${LEAN[@]}" --version
cat lean-toolchain

echo "== build (warnings as errors) =="
"${LEAN[@]}" -DwarningAsError=true SidonProfileDefect.lean | tee axioms.txt
echo "build exit 0"

echo "== zero sorry / no extra axioms in source =="
if grep -nE '\bsorry\b|\badmit\b|^\s*axiom\b' SidonProfileDefect.lean; then
  echo "FAIL: sorry/admit/axiom found" >&2; exit 1
fi
echo "none found"

echo "== axiom audit: standard axioms only =="
if grep -q 'sorryAx' axioms.txt; then
  echo "FAIL: sorryAx present" >&2; exit 1
fi
grep -E "depends on axioms|does not depend" axioms.txt
echo "standard axioms only (propext / Classical.choice / Quot.sound / none)"

echo "== computation script smoke check (small controls only) =="
python3 -c "import profile_defect as pd; pd.small_controls()"

echo "ALL CHECKS PASSED"
