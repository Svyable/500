#!/usr/bin/env bash
set -euo pipefail
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
lake build 2>&1 | tee "$tmp/build"
if grep -Eq 'warning:|sorryAx' "$tmp/build"; then exit 1; fi
files=(TaylorShadow ThreePlusOneSplice HankelCube IntervalCover QuadraticResultant MixedResultant CubicDiscriminantFold)
{
  echo 'import Wirsing'
  for name in "${files[@]}"; do
    sed -nE 's/^theorem ([a-zA-Z0-9_]+).*/#print axioms WirsingCubic.\1/p' "$name.lean"
  done
} > "$tmp/Audit.lean"
lake env lean "$tmp/Audit.lean" | tee "$tmp/results"
python3 - "$tmp" <<'PY'
import pathlib,re,sys
d=pathlib.Path(sys.argv[1])
wanted={s.split()[-1] for s in (d/'Audit.lean').read_text().splitlines()[1:]}
assert 'WirsingCubic.inflection_product_floor' in wanted
seen=set()
for line in (d/'results').read_text().splitlines():
    m=re.fullmatch(r"'([^']+)' (?:depends on axioms: \[(.*)\]|does not depend on any axioms)",line)
    assert m,line
    assert set((m[2] or '').split(', ')) <= {'','propext','Classical.choice','Quot.sound'},line
    seen.add(m[1])
assert seen==wanted
print(len(seen),'declarations checked')
PY
# Drop the rational-root exclusion. The cubic X^3 + X at zero refutes the result.
cat > "$tmp/Negative.lean" <<'LEAN'
import Wirsing
open WirsingCubic
example : (1 : ℝ)/18 ≤ |(1 : ℝ)| * |taylorShift1 1 0 1 0| * |taylorShift2 0 1 0| := by
  norm_num [taylorShift1, taylorShift2]
LEAN
if lake env lean "$tmp/Negative.lean" > "$tmp/reject" 2>&1; then exit 1; fi
grep '⊢ False' "$tmp/reject"
