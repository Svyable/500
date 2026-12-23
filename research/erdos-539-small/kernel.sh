#!/usr/bin/env bash
set -euo pipefail
export LEAN_PATH="$LEAN_PATH:$PWD"
mkdir -p e539cert
: > audit.log
for mod in Erdos539 RankCNF539; do
  lean -DwarningAsError=true -o "$mod.olean" "$PWD/$mod.lean" | tee -a audit.log
done
lean -DwarningAsError=true --run Gen539.lean
mv e539cert/lean.cnf e539cert/input.cnf
python3 generator.py
cmp e539cert/input.cnf e539cert/python.cnf
python3 audit539.py
python3 -O audit539.py
for mod in Cert539 Model539 Close539Fast Exact539; do
  lean -DwarningAsError=true -o "$mod.olean" "$PWD/$mod.lean" | tee -a audit.log
done
test "$(grep -c 'depends on axioms' audit.log)" -eq 14
python3 - <<'PY'
import re
lines = [x for x in open('audit.log') if 'depends on axioms' in x]
for line in lines:
    axioms=set(re.search(r'\[([^\]]*)\]',line).group(1).split(', '))
    if not axioms <= {'propext','choice','Classical.choice','Quot.sound'}:
        raise RuntimeError(line)
print('14 transitive axiom audits accepted')
PY
for mod in Erdos539 RankCNF539 Cert539 Model539 Close539Fast Exact539; do
  leanchecker "$mod"
done
python3 - <<'PY'
from pathlib import Path
p=Path('e539cert/proof.lrat').read_text().splitlines()[0].split()
z=p.index('0',1)
Path('e539cert/bad.lrat').write_text(' '.join(p[:z+1]+['0'])+'\n')
PY
if lean "$PWD/Bad539.lean" > negative.log 2>&1; then
  echo 'Corrupt LRAT unexpectedly accepted'; exit 1
fi
grep 'no refutation' negative.log
