#!/usr/bin/env bash
set -euo pipefail
src="$(cd "$(dirname "$0")" && pwd)"
cd "${1:?supply the pinned mathlib checkout}"
test "$(git rev-parse HEAD)" = fc4f59e577feb1a4956671bc04ac18aaaf8cd842
git diff --exit-code
git diff --cached --exit-code
unset LEAN_PATH
python3 "$src/replay.py"
python3 -O "$src/replay.py"
work="$(mktemp -d)"
trap 'rm -rf "$work"' EXIT
export LEAN_PATH="$work:$(lake env printenv LEAN_PATH)"
export PATH="$(lake env printenv PATH)"
lean --version | grep -F 'version 4.36.0,'
if grep -nE '\b(sorry|admit|sorryAx|native_decide|axiom|unsafe|implemented_by)\b' "$src"/*.lean; then
  exit 1
fi
echo "Building PDCommon"
lean --root="$src" -DwarningAsError=true -o "$work/PDCommon.olean" \
  "$src/PDCommon.lean" | tee "$work/log"
python3 - "$work/log" <<'AUDIT'
import re, sys
from pathlib import Path
expected = {
    'Atlas426.PDCommon.exact_falsifier',
    'Atlas426.PDCommon.pdComplement_F0',
    'Atlas426.PDCommon.pdComplement_F1',
    'Atlas426.PDCommon.no_common_complement',
}
allowed = {'propext', 'Classical.choice', 'Quot.sound'}
for line in Path(sys.argv[1]).read_text().splitlines():
    m = re.fullmatch(r"'([^']+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)", line)
    if not m or m[1] not in expected:
        raise SystemExit('Unexpected report ' + line)
    expected.remove(m[1])
    if {a.strip() for a in (m[2] or '').split(',') if a.strip()} - allowed:
        raise SystemExit('Unexpected axiom ' + line)
if expected:
    raise SystemExit('Missing reports ' + str(expected))
print('All 4 axiom checks passed')
AUDIT
LEAN_NUM_THREADS=1 "$(lean --print-prefix)/bin/leanchecker" --verbose PDCommon
echo "PD_COMMON_CHECK_PASS"
