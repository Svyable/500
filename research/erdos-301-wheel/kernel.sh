#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
python3 generate.py
# Verify the solver transport independently, even under python -O.
python3 verify.py
python3 -O verify.py
export LEAN_PATH="$PWD/mathlib:${LEAN_PATH:-}"
# Do not use native_decide. The kernel checks ordinary generated proof terms.
for f in HarmonicRUP HarmonicTiling HarmonicCNF IndexBridge WheelCount RawLRATMacro MathlibLRATBridge; do
  lean -DwarningAsError=true -o "mathlib/$f.olean" "$PWD/mathlib/$f.lean" | tee "mathlib/$f.log"
  leanchecker "$f"
done
for i in $(seq 1 18); do
  lean -DwarningAsError=true -o "mathlib/MLcert$i.olean" "$PWD/mathlib/MLcert$i.lean" | tee "mathlib/MLcert$i.log"
  leanchecker "MLcert$i"
done
for f in MLThresholds18 Box18; do
  lean -DwarningAsError=true -o "mathlib/$f.olean" "$PWD/mathlib/$f.lean" | tee "mathlib/$f.log"
  leanchecker "$f"
done
python3 - <<'PYAUDIT'
import re
from pathlib import Path
allowed={"propext","Classical.choice","Quot.sound"}
expected={f"MLcert{i}": [f"Erdos301.MLcert{i}.proof"] for i in range(1,19)}
expected["MLThresholds18"]=[f"Erdos301.omit{i}" for i in range(1,19)]
expected["Box18"]=["Erdos301.bound","Erdos301.bound_83","Erdos301.upper_eighty_three_hundredths"]
for m,ns in expected.items():
    rows=dict(re.findall(r"'([^']+)' depends on axioms:\s*\[([^\]]*)\]",Path(f"mathlib/{m}.log").read_text()))
    if set(rows)!=set(ns):raise SystemExit(f"Missing/unexpected endpoint {m}: {set(rows)^set(ns)}")
    for n,ax in rows.items():
        if not set(re.split(r",\s*",ax)).issubset(allowed):raise SystemExit(f"Unexpected axioms {n}: {ax}")
print("39 named endpoints: standard axioms only")
PYAUDIT
python3 - <<'PYNEG'
from pathlib import Path
p=Path("ladder4,3,2,2/t1.cnf")
lines=p.read_text().splitlines()
lines[1]="1 -1 0"
Path("ladder4,3,2,2/bad.cnf").write_text("\n".join(lines)+"\n")
Path("mathlib/Bad.lean").write_text('import RawLRATMacro\nraw_lrat bad (include_str "../ladder4,3,2,2/bad.cnf") (include_str "../ladder4,3,2,2/t1.lrat")\n')
PYNEG
if lean -DwarningAsError=true "$PWD/mathlib/Bad.lean" > bad.log 2>&1; then
  echo "Corrupted certificate unexpectedly accepted"; exit 1
fi
grep -q "not unit" bad.log
cat bad.log
rm -f mathlib/Bad.lean bad.log

