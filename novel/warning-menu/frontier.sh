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
names = [s.split()[-1] for s in Path('Frontier.lean').read_text().splitlines()
         if s.startswith('#print axioms ')]
if len(set(names)) != 63 or len(names) != len(lines) or len(lines) != 63:
    raise SystemExit('Missing or duplicate audit')
for name, line in zip(names, lines):
    if line.split()[0].strip("'") != name:
        raise SystemExit('Unexpected axiom report for ' + name)
    if 'does not depend on any axioms' in line:
        continue
    if 'depends on axioms: [' not in line or not set(line.split('[')[1].strip(']').split(', ')) <= {'Classical.choice','propext','Quot.sound'}:
        raise SystemExit(line)
PY
for module in Warning Witness Seven SharedCap SharedUnit SharedJoint Six GapBound Roster Balanced Matched Separation Numbered; do
  lake env leanchecker -v "$module"
done
lake env lean -o .lake/build/lib/lean/Frontier.olean Frontier.lean
lake env leanchecker -v --fresh Frontier
