#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
lean --version | grep -F 'version 4.36.0,'
if grep -nE '\b(sorry|admit|sorryAx|native_decide|axiom|unsafe|implemented_by)\b' Solution.lean; then exit 1; fi
lake build Challenge Solution
log=$(mktemp)
trap 'rm -f "$log"' EXIT
lake env lean -DwarningAsError=true Solution.lean | tee "$log"
python3 - "$log" <<'PY'
import re,sys
want={'obstruction','classify','lattice_counterexample','count','counterexample','deletion','least','failure'}
for line in open(sys.argv[1]):
    m=re.fullmatch(r"'(?:Atlas426.Newman.Grid|SixTiles)\.(\w+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)",line.strip())
    if not m or m[1] not in want: sys.exit('Unexpected output '+line)
    want.remove(m[1])
    if set((m[2] or '').split(', '))-{'','propext','Classical.choice','Quot.sound'}: sys.exit(line)
if want: sys.exit(str(want))
PY
lake env leanchecker --verbose Solution
