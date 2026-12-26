#!/usr/bin/env bash
set -euo pipefail
export LEAN_PATH="$PWD:${LEAN_PATH:-}"
lean --version
for m in Multiplier Exclusions Bridge Fixed Normalized Collision Joint Reflection Orbits Least Gap Sharp Eight Edge Window Mirror Semiprime; do
  if grep -Enw 'axiom|admit|sorry|native_decide' "$m.lean"; then exit 1; fi
  lean -s32768 -o "$m.olean" "$m.lean" | tee "$m.log"
  python3 - "$m" <<'PY'
from pathlib import Path
import re, sys
m = sys.argv[1]
s = Path(m+".log").read_text()
reports = re.findall(r"depends on axioms: \[([^\]]*)\]|does not depend on any axioms",s)
assert len(reports) == Path(m+".lean").read_text().count("#print axioms") > 0
for entry in reports:
    assert set(re.findall(r"[\w.]+",entry)) <= {"Classical.choice","propext","Quot.sound"}
PY
  leanchecker --verbose "$m"
done
