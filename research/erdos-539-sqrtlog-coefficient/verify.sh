#!/usr/bin/env bash
set -euo pipefail
ROOT="$(cd "$1" && pwd)"
DONOR="$(cd "$2" && pwd)"
PIN=09e61b4b3c04bb09bb98bdc924eae7365747fcda
test "$(git -C "$DONOR" rev-parse HEAD)" = "$PIN"
SRC="$DONOR/research/erdos539-logarithmic-scale/lean"
export LEAN_PATH="$ROOT:$SRC:${LEAN_PATH:-}"
modules=(SharpCore SharpAlgebra SharpAsymptotic SharpCompression SharpReflection SharpReduction SharpPrefix SharpOneSided SharpProduct SharpOrthant SharpFinite SharpNumber)
(
  cd "$SRC"
  for m in "${modules[@]}"; do
    lean -j 1 -DwarningAsError=true -o "$m.olean" "$m.lean"
  done
  leanchecker SharpNumber
)
cd "$ROOT"
for m in ImprovedNumber ImprovedSolution ScalarControl; do
  if grep -nE '\b(sorry|admit|native_decide|axiom)\b' "$m.lean"; then exit 1; fi
  lean -j 1 -DwarningAsError=true -o "$m.olean" "$m.lean" | tee "$m.audit.log"
  leanchecker "$m"
done
python3 - <<'PY'
import re
from pathlib import Path
expected={'Erdos539Sharp.scalar_sqrtlog_30','Erdos539Sharp.positive_cofactor_log_60',
          'Erdos539Sharp.zero_inclusive_log_64','Erdos539Sharp.zero_inclusive_lower_64',
          'Erdos539Sharp.erdos539_sqrtlog_lower_64','Erdos539Control.scalar_not_10'}
allow={'propext','Classical.choice','choice','Quot.sound'}
rows={}
for p in Path('.').glob('*.audit.log'):
    rows.update(dict(re.findall(r"'([^']+)' depends on axioms:\s*\[([^\]]*)\]",p.read_text())))
if not expected <= set(rows) or any(not set(x.strip() for x in ax.split(',')).issubset(allow) for ax in rows.values()):
    raise RuntimeError(f'Bad or missing axiom audit: {rows}')
print('All endpoints use only standard axioms.')
PY
