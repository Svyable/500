#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
lean --version
for m in ResidueLift RampLaw CurvatureEnergy PoincareTransfer; do
    if grep -nE '\b(sorry|admit|native_decide|axiom)\b' "$m.lean"; then exit 1; fi
    LEAN_PATH="$PWD" lean -DwarningAsError=true -o "$m.olean" "$m.lean" | tee "$m.log"
    LEAN_PATH="$PWD" leanchecker -v "$m"
done
python3 - <<'PY'
import re
from pathlib import Path
mods=('ResidueLift','RampLaw','CurvatureEnergy','PoincareTransfer')
log='\n'.join(Path(p+'.log').read_text() for p in mods)
rows=re.findall(r"'([^']+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)",log)
if len(rows)!=50 or len(set(n for n,_ in rows))!=50:
    raise SystemExit(rows)
for n, ax in rows:
    if set(a.strip() for a in ax.split(',') if a.strip())-{'propext','Classical.choice','Quot.sound'}:
        raise SystemExit((n,ax))
print('50 standard-only endpoint axiom audits')
PY
# Change the coefficient only in the statement of the fundamental identity.
sed '0,/H+1)\*impulse d 1/s//H)*impulse d 1/' RampLaw.lean > BadRamp.lean
trap 'rm -f BadRamp.lean BadRamp.log' EXIT
if cmp -s RampLaw.lean BadRamp.lean; then exit 1; fi
if lean -DwarningAsError=true BadRamp.lean >BadRamp.log 2>&1; then
    echo 'invalid recurrence accepted'; exit 1
fi
grep -q 'error:' BadRamp.log
echo 'invalid recurrence rejected'
python3 -O controls.py
