#!/usr/bin/env bash
set -euo pipefail
g++ -std=c++17 -O3 directions.cpp -o directions
./directions > hist
python3 verify_directions.py < hist | python3 verify.py
sed '1s/568560975872/568560975873/' hist > corrupt
if python3 verify_directions.py < corrupt > rejected 2>&1; then exit 1; fi
grep -F 'ValueError: (Counter' rejected
python3 faces.py
export LEAN_PATH="$LEAN_PATH:."
for m in Directions Phase Loss; do
  lean -DwarningAsError=true -o "$m.olean" "$m.lean" | tee "$m.log"
  leanchecker "$m"
done
python3 - <<'PY'
import re, pathlib
for module,names in [('Directions',['K6Directions.average','K6Directions.equality']),
                     ('Phase',['CubePhase.flat_iff_switch']),
                     ('Loss',['CubePhase.optimal','CubePhase.rigidity'])]:
    log = pathlib.Path(module+'.log').read_text()
    for name in names:
        m = re.search("'"+re.escape(name)+r"' depends on axioms: \[([^\]]*)\]",log)
        if not m or set(m[1].split(', ')) - {'propext','Classical.choice','Quot.sound'}:
            raise SystemExit('unexpected audit for '+name)
PY
