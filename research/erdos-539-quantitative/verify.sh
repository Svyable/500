#!/usr/bin/env bash
set -euo pipefail
# Run from the Mathlib checkout, with rate539 directory as parameter.
ROOT="$(cd "$1" && pwd)"
export LEAN_PATH="${LEAN_PATH:-}:$ROOT/pfrsrc:$ROOT/addcombi:$ROOT"
cd "$ROOT"
python3 prepare_donor.py donor/lean4web/Erdos539SqrtLean4Web.lean
test "$(git -C pfrsrc rev-parse HEAD)" = 54dc86a9c2eb28daf5b9f7593205cdc12345f27c
test "$(git -C donor rev-parse HEAD)" = 78e0a02a462321e110c182b58e48dbbb8280ad4b
python3 build_pfr.py
if grep -nE '\b(sorry|admit|native_decide|axiom)\b' Quantitative*.lean KitaGeometry.lean KitaBridge.lean; then
    echo 'Unexpected admission or native oracle' >&2
    exit 1
fi
leanchecker PFR.WeakPFR
for m in KitaGeometry KitaBridge QuantitativeAlgebra QuantitativeTransfer QuantitativeGeometry QuantitativeCofactor; do
    lean -j 1 -DwarningAsError=true -o "$m.olean" "$m.lean" | tee "$m.audit.log"
    leanchecker "$m"
done
python3 - <<'PY'
import re
from pathlib import Path
expected={'unequal_step','log_step','mixed_growth_asymmetric','fixed_dimension_log','logarithmic_transfer','cofactor_log_bound','cofactor_power_bound','cofactor_log_rate','cofactor_zero_inclusive'}
allow={'propext','Classical.choice','choice','Quot.sound'}
rows={}
for p in Path('.').glob('*.audit.log'):
    rows.update(dict(re.findall(r"'Erdos539Quantitative\.([^']+)' depends on axioms:\s*\[([^\]]*)\]",p.read_text())))
if set(rows)!=expected or any(not set(x.strip() for x in ax.split(',')).issubset(allow) for ax in rows.values()):
    raise RuntimeError(f'Expected standard transitive axioms: {rows}')
print('Nine quantitative endpoints: standard axioms only')
PY
python3 audit.py
python3 -O audit.py
cat > BadRate.lean <<'LEAN'
import QuantitativeAlgebra
open Erdos539Quantitative
example : (1/2+1/5*(1/2)*(1/2))*T 1 1 2≤R 1 1 2 := by
  norm_num [T,R]
LEAN
if lean -DwarningAsError=true BadRate.lean >bad-rate.log 2>&1; then
    echo 'False strengthened constant admitted' >&2
    exit 1
fi
grep -E 'unsolved goals|false|False' bad-rate.log
