#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
tmp="$(mktemp -d)"
trap 'rm -rf "$tmp"' EXIT
export LEAN_PATH="$tmp"
export LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-1}"
lean --version | grep -F 'version 4.36.0,'
cp ../399-plane-density/{Density,Boundary}.lean NormalForm.lean UniquePlane.lean "$tmp/"
g++ -std=c++17 -O3 -Wall -Wextra -Werror direct.cpp -o "$tmp/direct"
"$tmp/direct" > "$tmp/census"
grep -v '^four ' "$tmp/census"
python3 orbit.py "$tmp/census"
python3 -O orbit.py "$tmp/census"
cd "$tmp"
if grep -nE '\b(sorry|admit|native_decide|sorryAx|unsafe|axiom)\b' *.lean; then exit 1; fi
for m in Density Boundary NormalForm UniquePlane; do
  lean -DwarningAsError=true -o "$m.olean" "$m.lean" | tee -a audit
done
python3 - <<'PY'
import re
expected = {'completion', 'Plane.upper', 'Plane.lower', 'Plane.sharp', 'Plane.eleven',
            'Normal.linear', 'Normal.inject', 'Normal.separated', 'Normal.thirty_six',
            'Extension.two_extra', 'Extension.three_full', 'Extension.five_cap'}
for line in open('audit'):
    m = re.fullmatch(r"'TernaryDensity\.([^']+)' (?:does not depend on any axioms|depends on axioms: \[([^\]]+)\])\s*", line)
    if not m or (m[2] and set(m[2].split(', ')) - {'propext','Classical.choice','Quot.sound'}):
        raise SystemExit(line)
    expected.remove(m[1])
if expected:
    raise SystemExit(str(expected))
PY
for m in Density Boundary NormalForm UniquePlane; do
  "$(lean --print-prefix)/bin/leanchecker" --verbose "$m"
done
echo "All checks passed"
