#!/usr/bin/env bash
# Run from a clean build directory with QuenchCerts/ and the Mathlib cache.
set -euo pipefail
export LEAN_PATH="$LEAN_PATH:."
if grep -En '\b(sorry|admit|sorryAx|native_decide|axiom)\b' QuenchCerts/*.lean; then exit 1; fi
build_module() {
  echo "Building $1"
  lean -j2 -DwarningAsError=true -o "QuenchCerts/$1.olean" "QuenchCerts/$1.lean" | tee "$1.log"
}
prereqs=(GraphonDef Witness89c Algebra89c Kernel16 BaseGraphsCommon)
for m in "${prereqs[@]}"; do build_module "$m"; done
(build_module DeltaEval89c; build_module BaseGraphs2; build_module BaseGraphs3) &
pid=$!
build_module BaseGraphs0
build_module BaseGraphs1
wait "$pid"
build_module BaseEval89c
build_module Constant_89c
build_module Mirror
build_module ULabels
build_module TwoLabelBound
python3 - <<'PY'
import re
from pathlib import Path
text = ''.join(Path(n+'.log').read_text() for n in ('Constant_89c','Mirror','ULabels','TwoLabelBound'))
for name in ('finite_refined','c89c_le_exact','beats_arifuddin','refined_normalized',
             'mirrorDensity','tilted_symm','tilted_bound','genuine','family_improves',
             'family_beats_arifuddin','twoLabel_improves','twoLabel_ramsey','twoLabel_finite'):
    m = re.search(r"'QuenchCerts\."+name+r"' depends on axioms: \[([^\]]*)\]",text)
    if not m or set(m[1].split(', ')) - {'propext','Classical.choice','Quot.sound'}:
        raise SystemExit('bad audit: '+name)
PY
# Break a nonzero Walsh certificate. Its proof must reject the changed integer.
python3 - <<'PY'
from pathlib import Path
import re
s=Path('QuenchCerts/BaseGraphs0.lean').read_text()
s,n=re.subn(r'(theorem g0_b : .*? = )(\d+)',lambda m:m[1]+str(int(m[2])+1),s)
if n!=1: raise ValueError('missing certificate')
Path('RejectCount.lean').write_text(s.split('theorem g4_r')[0]+'end QuenchCerts\n')
PY
if lean RejectCount.lean > reject-count.log 2>&1; then exit 1; fi
grep -Fx 'is false' reject-count.log
replay_modules() {
  for m in "$@"; do
    echo "Replaying $m"
    leanchecker "QuenchCerts.$m"
  done
}
replay_modules "${prereqs[@]}" BaseGraphs0 BaseGraphs1 BaseGraphs2 &
pid=$!
replay_modules DeltaEval89c BaseGraphs3 BaseEval89c Constant_89c Mirror ULabels TwoLabelBound
wait "$pid"
