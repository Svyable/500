#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
python3 controls.py
python3 -O controls.py
export PATH="$HOME/.elan/bin:$PATH"
lean --version | grep -F 'version 4.36.0'
if grep -En '\b(sorry|sorryAx|admit|native_decide|axiom)\b' Edwards.lean; then exit 1; fi
lean -DwarningAsError=true Edwards.lean | tee audit.log
python3 - <<'PY'
import re, pathlib
log = pathlib.Path('audit.log').read_text()
for name in ('neighbourhood_pages_eq neighbourhood_pages_le pageSum_le '
             'eqCount_add_deg eqSum_add_two_mul_deg_sq weightedSum_le '
             'weightedSum_eq_quad length_mul_pageSum_eq_quad '
             'length_mul_pageSum_le bk_pos_of_gt_quarter edwards '
             'edwards_six_mul_bk_gt edwards_unconditional_false '
             'degreeVariance_add pageDeficitSum_add triangleExcess_add '
             'edwards_stability edwards_stability_bounds '
             'edwards_equality_structure complete3Partite_arithmetic').split():
    match = re.search(r"'Erdos80Edwards\." + name + r"' depends on axioms: \[([^\]]*)\]", log)
    if not match or set(match[1].split(', ')) - {'propext', 'Quot.sound', 'Classical.choice'}:
        raise SystemExit('Missing or unexpected dependencies for ' + name)
print('axiom audit PASS (standard three only)')
PY
rm -f audit.log
