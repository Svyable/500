#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
lean --version
lean -DwarningAsError=true -o Guard.olean Guard.lean | tee audit.log
LEAN_PATH=. leanchecker -v Guard
python3 - <<'PY'
import re
from pathlib import Path
s=Path('Guard.lean').read_text()
names=set(re.findall(r'^#print axioms (\S+)$',s,re.M))
rows=re.findall(r"'Guard460\.(\w+)' depends on axioms: \[([^\]]*)\]",Path('audit.log').read_text())
if len(rows)!=7 or {n for n,_ in rows}!=names:
    raise SystemExit(rows)
for n,ax in rows:
    if set(a.strip() for a in ax.split(',') if a.strip())-{'propext','Classical.choice','Quot.sound'}:
        raise SystemExit((n,ax))
if re.search(r'\b(sorry|admit|native_decide)\b',s):
    raise SystemExit('admission')
print('7 audited standard-only declarations')
PY
sed 's/p%q=1) :/p%q=0) :/' Guard.lean > InvalidGuard.lean
trap 'rm -f InvalidGuard.lean InvalidGuard.log' EXIT
if cmp -s Guard.lean InvalidGuard.lean; then exit 1; fi
if lean -DwarningAsError=true InvalidGuard.lean >InvalidGuard.log 2>&1; then exit 1; fi
grep -q 'error:' InvalidGuard.log
echo 'Invalid guard congruence rejected'
python3 -O check_guard.py
