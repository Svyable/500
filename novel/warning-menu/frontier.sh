#!/bin/sh
set -eu
python3 verify_seven.py
python3 family.py
python3 check_half.py
lake build Warning
lake env lean -DwarningAsError=true Frontier.lean > audit.log
cat audit.log
python3 - <<'PY'
from pathlib import Path
lines = Path('audit.log').read_text().splitlines()
names = [s.split()[-1] for s in Path('Frontier.lean').read_text().splitlines()
         if s.startswith('#print axioms ')]
if len(lines) != len(names) or len(set(names)) != 48:
    raise SystemExit('Missing or duplicate audit')
for name, line in zip(names, lines):
    if not line.startswith(f"'{name}' "):
        raise SystemExit(f"Expected {name}, got {line}")
    if 'does not depend on any axioms' in line:
        continue
    if 'depends on axioms: [' not in line or not set(line.split('[')[1].strip(']').split(', ')) <= {'Classical.choice','propext','Quot.sound'}:
        raise SystemExit(line)
PY
for module in Warning Witness Seven Family Moments HalfBlocks Half; do
  lake env leanchecker -v "$module"
done
lake env lean -o .lake/build/lib/lean/Frontier.olean Frontier.lean
lake env leanchecker -v --fresh Frontier
