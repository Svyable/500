#!/bin/sh
set -eu
python3 verify_seven.py
python3 family.py
python3 check_response.py
lake build Warning
lake env lean -DwarningAsError=true Frontier.lean > audit.log || { cat audit.log; exit 1; }
cat audit.log
python3 - <<'PY'
from pathlib import Path
lines = Path('audit.log').read_text().splitlines()
if len(lines) != 53:
    raise SystemExit('Missing audit')
for line in lines:
    if 'does not depend on any axioms' in line:
        continue
    if 'depends on axioms: [' not in line or not set(line.split('[')[1].strip(']').split(', ')) <= {'Classical.choice','propext','Quot.sound'}:
        raise SystemExit(line)
PY
for module in Warning Witness Seven SharedCap SharedUnit SharedJoint Six GapBound Roster Balanced Matched Separation; do
  lake env leanchecker -v "$module"
done
lake env lean -o .lake/build/lib/lean/Frontier.olean Frontier.lean
lake env leanchecker -v --fresh Frontier
