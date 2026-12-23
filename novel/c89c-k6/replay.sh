#!/usr/bin/env bash
set -euo pipefail
g++ -std=c++17 -O3 directions.cpp -o directions
./directions > hist
python3 verify_directions.py < hist | python3 verify.py
sed '1s/568560975872/568560975873/' hist > corrupt
if python3 verify_directions.py < corrupt > rejected 2>&1; then exit 1; fi
grep -F 'ValueError: (Counter' rejected
python3 faces.py
g++ -std=c++17 -O3 curvature.cpp -o curvature
./curvature > marks
python3 curvature.py < marks
sed "1s/3406068449280/0/" marks > undercount
if python3 curvature.py < undercount > curvature.log 2>&1; then exit 1; fi
grep -F "ValueError: insufficient curvature" curvature.log
g++ -std=c++17 -O3 extensions.cpp -o extensions
./extensions
sed 's/192\*r\*s/191*r*s/' extensions.cpp > wrong.cpp
g++ -std=c++17 -O3 wrong.cpp -o wrong
ulimit -c 0
sed "s/158104289280/158104289281/" directions.cpp > badjoint.cpp
g++ -std=c++17 -O3 badjoint.cpp -o badjoint
if ./badjoint > badjoint.log 2>&1; then exit 1; fi
grep -F "what():  joint counts" badjoint.log
sed "s/41964011520/41964011521/" directions.cpp > badcount.cpp
g++ -std=c++17 -O3 badcount.cpp -o badcount
if ./badcount > badcount.log 2>&1; then exit 1; fi
grep -F "what():  edge groups" badcount.log
if ./wrong > negative.log 2>&1; then exit 1; fi
grep -F 'what():  blue' negative.log
export LEAN_PATH="$LEAN_PATH:."
for m in Directions Phase Loss Bound Witness UPhase USaving Regular EdgeMeans Weighted Joint Scalar Four Parity Cycle Freedom; do
  lean -DwarningAsError=true -o "$m.olean" "$m.lean" | tee "$m.log"
  leanchecker "$m"
done
python3 - <<'PY'
import re, pathlib
for n in ['unit_interval','reproduce_listed','beats_listed','beats_uint32','upper']:
    if "'K6."+n+"' does not depend on any axioms" not in pathlib.Path('Witness.log').read_text():
        raise SystemExit('unexpected witness audit: '+n)
for module,names in [('Directions',['K6Directions.average','K6Directions.equality']),
                     ("Four",["Both.four_triples"]),
                     ("Parity",["Both.parity_face"]),
                     ("Cycle",["Both.square_change","Both.rectangle_change"]),
                     ("Freedom",["Both."+n for n in "clip_error table polar tail_cap phase_budget comparison".split()]),
                     ("Weighted",["Joint.weighted_matching","Joint.weighted_face"]),
                     ("Joint",["Joint.layer_block","Joint.reference","Joint.all_faces","Joint.rigidity"]),
                     ("Scalar",["Joint.continuous_comparison"]),
                     ("EdgeMeans",["EdgeMeans."+n for n in "triple repeated powers pair_cost margin quartic fourth_upper face_linear rect_bound combine".split()]),
                     ('Regular',['Regular.moments','Regular.triple','Regular.binary_min','Regular.dominates']),
                     ('Phase',['CubePhase.flat_iff_switch']),
                     ('Loss',['CubePhase.optimal','CubePhase.rigidity']),
                     ('UPhase',['UPhase.matching','UPhase.reflection','UPhase.face_bound']),
                     ('USaving',['UPhase.weighted_face','UPhase.no_saving'])]:
    log = pathlib.Path(module+'.log').read_text()
    for name in names:
        m = re.search("'"+re.escape(name)+r"' depends on axioms: \[([^\]]*)\]",log)
        if not m or set(m[1].split(', ')) - {'propext','Classical.choice','Quot.sound'}:
            raise SystemExit('unexpected audit for '+name)
PY
