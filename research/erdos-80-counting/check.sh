#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
python3 controls.py
python3 -O controls.py
export PATH="$HOME/.elan/bin:$PATH"
lean --version | grep -F 'version 4.36.0'
if grep -En '\b(sorry|sorryAx|admit|native_decide|axiom)\b' Counting.lean; then exit 1; fi
lean -DwarningAsError=true Counting.lean | tee audit.log
python3 - <<'PY'
import re, pathlib
log = pathlib.Path('audit.log').read_text()
for name in 'deg_add_le two_mul_sum_deg_sq counting_core_directed counting_core cauchy weak_lower_bound edwards_not_from_weak'.split():
    match = re.search(r"'Erdos80Counting\." + name + r"' depends on axioms: \[([^\]]*)\]", log)
    if not match or set(match[1].split(', ')) - {'propext', 'Quot.sound', 'Classical.choice'}:
        raise SystemExit('Missing or unexpected dependencies for ' + name)
print('axiom audit PASS (standard three only)')
PY
rm -f audit.log
