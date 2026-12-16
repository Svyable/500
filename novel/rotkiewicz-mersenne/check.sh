#!/usr/bin/env bash
set -euo pipefail
src="$(cd "$(dirname "$0")" && pwd)"
cd "${1:?supply the pinned mathlib checkout}"
test "$(git rev-parse HEAD)" = fc4f59e577feb1a4956671bc04ac18aaaf8cd842
git diff --exit-code
git diff --cached --exit-code
unset LEAN_PATH
work="$(mktemp -d)"
trap 'rm -rf "$work"' EXIT
export LEAN_PATH="$work:$(lake env printenv LEAN_PATH)"
export PATH="$(lake env printenv PATH)"
lean --version | grep -F 'version 4.36.0,'
modules=(Rotkiewicz MersenneSimplePart)
if grep -nE '\b(sorry|admit|sorryAx|native_decide|axiom|unsafe|implemented_by)\b' "$src"/*.lean; then
  exit 1
fi
for module in "${modules[@]}"; do
  echo "Building $module"
  lean --root="$src" -DwarningAsError=true -o "$work/$module.olean" "$src/$module.lean" | tee -a "$work/log"
done
python3 - "$work/log" <<'AUDIT'
import re, sys
from pathlib import Path
expected=set("""
Mersenne.rotkiewicz_infinite_non_wieferich_of_squarefree_mersenne
MersenneSimplePart.erdos936_mersenne_iff
MersenneSimplePart.not_wieferich_of_dvd_U
MersenneSimplePart.dvd_U_pred
MersenneSimplePart.U_unbounded_iff
MersenneSimplePart.U_eq_of_squarefree
MersenneSimplePart.rotkiewicz_via_U
""".split())
allowed={'propext','Classical.choice','Quot.sound'}
lines=[]
for raw in Path(sys.argv[1]).read_text().splitlines():
    if raw.startswith(' ') and lines:
        lines[-1] += ' ' + raw.strip()
    else:
        lines.append(raw)
for line in lines:
    m = re.fullmatch(r"'([^']+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)", line)
    if not m or m[1] not in expected:
        raise SystemExit('Unexpected report ' + line)
    expected.remove(m[1])
    if {a.strip() for a in (m[2] or '').split(',') if a.strip()} - allowed:
        raise SystemExit('Unexpected axiom ' + line)
if expected:
    raise SystemExit('Missing reports ' + str(expected))
print('All 7 axiom checks passed')
AUDIT
for module in "${modules[@]}"; do
  LEAN_NUM_THREADS=1 "$(lean --print-prefix)/bin/leanchecker" --verbose "$module"
done
