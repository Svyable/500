#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
log=$(mktemp)
trap 'rm -f "$log"' EXIT
lean -DwarningAsError=true Audit.lean | tee "$log"
python3 - "$log" <<'PY'
import pathlib, re, sys
names = [line.split()[-1] for line in pathlib.Path("Audit.lean").read_text().splitlines()
         if line.startswith("#print axioms")]
lines = pathlib.Path(sys.argv[1]).read_text().splitlines()
if len(set(names)) != 83 or len(lines) != len(names):
    raise SystemExit("Unexpected audit count")
for name, line in zip(names, lines):
    match = re.fullmatch(re.escape("'" + name + "'") +
        r" (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)", line)
    if not match or {a.strip() for a in (match[1] or "").split(",") if a.strip()} - {
        "propext", "Classical.choice", "Quot.sound"}:
        raise SystemExit("Failed audit for " + name)
PY
leanchecker --verbose Gap
leanchecker --verbose Cut
leanchecker --verbose Frame
leanchecker --verbose Pairs
leanchecker --verbose Balance
leanchecker --verbose Cycles
leanchecker --verbose Charge
leanchecker --verbose Barrier
leanchecker --verbose Cover
leanchecker --verbose Hall
leanchecker --verbose Defect
leanchecker --verbose Compress
leanchecker --verbose Shadow
leanchecker --verbose Excess
leanchecker --verbose Descent
