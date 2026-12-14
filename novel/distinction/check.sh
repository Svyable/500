#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
export ELAN_TOOLCHAIN="$(cat lean-toolchain)"
lean --version | grep -F 'version 4.36.0'
if grep -nE '\b(sorry|admit|native_decide|axiom|sorryAx|unsafe)\b' *.lean; then exit 1; fi
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
cp *.lean "$tmp/"
checker="$(lean --print-prefix)/bin/leanchecker"
cd "$tmp"
export LEAN_PATH="$tmp"
for mod in Core Geometry Horizons Balance Joint Contrast Rotation Quantum ClassicalCost Capacity Frames Noise Tradeoff Trine Difference Rigidity Four Five Orientation Inverse Suffix Reservoir Margin Repetition Tilt Return Channel Dephase Fresh Cyclic Atlas Search Demo Switch PairTable Twin Probe Sharp; do
  lean -j1 -DwarningAsError=true -o "$mod.olean" "$mod.lean"
  "$checker" "$mod"
  echo "replayed $mod"
  echo "import $mod" >> Audit.lean
done
python3 - <<'PY'
import re,pathlib
names=[]
for f in ['Core','Geometry','Horizons','Balance','Joint','Contrast','Rotation','Quantum','ClassicalCost','Capacity','Frames','Noise','Tradeoff','Trine','Difference','Rigidity','Four','Five','Orientation','Inverse','Suffix','Reservoir','Margin','Repetition','Tilt','Return','Channel','Dephase','Fresh','Cyclic','Atlas','Search','Demo','Switch','PairTable','Twin','Probe','Sharp']:
    ns = re.search(r'^namespace (\S+)',pathlib.Path(f+'.lean').read_text(),re.M)[1]+'.'
    names.extend(ns + n for n in re.findall(r'^theorem (\w+)',pathlib.Path(f+'.lean').read_text(),re.M))
assert len(names)>=309 and len(names)==len(set(names))
with open('Audit.lean','a') as out:
    for name in names: print('#print axioms '+name,file=out)
PY
lean -j1 -DwarningAsError=true Audit.lean | tee audit.log
python3 - <<'PY'
import re,pathlib
names=re.findall(r'#print axioms (\S+)',pathlib.Path('Audit.lean').read_text())
s=pathlib.Path('audit.log').read_text()
for name in names:
    m=re.search(re.escape("'"+name+"' ")+r'(?:does not depend on any axioms|depends on axioms:\s*\[([^\]]*)\])',s)
    if not m: raise SystemExit('Missing audit '+name)
    if m[1] and not set(re.split(r',\s*',m[1])) <= {'propext','Quot.sound','Classical.choice'}:
        raise SystemExit(m[0])
print('Audited',len(names),'public theorems')
PY
