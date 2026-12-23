#!/usr/bin/env bash
set -euo pipefail
ROOT="$(cd "$1" && pwd)"
LOWER="$(cd "$2" && pwd)"
DONOR="$(cd "$3" && pwd)"
bash "$LOWER/verify.sh" "$LOWER" "$DONOR"
export LEAN_PATH="$ROOT:$LOWER:$ROOT/proofcouncil:$DONOR/research/erdos539-logarithmic-scale/lean:${LEAN_PATH:-}"
cd "$ROOT/proofcouncil"
for m in Basic DifferenceLower Bridge Base Suspension Iteration NumberBridge NumberLower Main; do
  lean -j 1 -DwarningAsError=true -o "Erdos539/$m.olean" "Erdos539/$m.lean"
done
leanchecker Erdos539.Main
cd "$ROOT"
for m in UpperScale UpperSharp LogTheta; do
  if grep -nE '\b(sorry|admit|native_decide|axiom)\b' "$m.lean"; then exit 1; fi
  lean -j 1 -DwarningAsError=true -o "$m.olean" "$m.lean" | tee "$m.audit.log"
  leanchecker "$m"
done
python3 - <<'PY'
import pathlib,re
expected={'Erdos539Sharp.positive_log_upper_two','Erdos539Sharp.literal_upper_two',
          'Erdos539Sharp.erdos539_log_scale_sharp','Erdos539Sharp.erdos539_log_correction_isTheta'}
allow={'propext','Classical.choice','choice','Quot.sound'}
rows={}
for p in pathlib.Path('.').glob('*.audit.log'):
    rows.update(dict(re.findall(r"'([^']+)' depends on axioms:\s*\[([^\]]*)\]",p.read_text())))
if not expected<=set(rows) or any(not set(x.strip() for x in ax.split(',')).issubset(allow) for ax in rows.values()):
    raise RuntimeError(rows)
print('Two-sided exact endpoints certified standard-only.')
PY

cat > BadBudget.lean <<'LEAN'
import UpperSharp
open Erdos539 Erdos539Sharp
example : iterPosConst 0 ≤ 5 := by decide
LEAN
if lean -DwarningAsError=true BadBudget.lean > bad-budget.log 2>&1; then
  echo "False base bound accepted"
  exit 1
fi
grep -E 'is false|decide.*failed|tactic.*decide|Tactic.*decide' bad-budget.log
