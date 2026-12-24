#!/bin/bash
set -euo pipefail
if grep -nE '\b(sorry|admit|native_decide|axiom|sorryAx)\b' $(find . -maxdepth 1 -name '*.lean' ! -name 'Challenge.lean'); then exit 1; fi
test "$(grep -c '^  sorry$' Challenge.lean)" -eq 1
lake --wfail build Solution
lake build Challenge
git diff --exit-code -- lake-manifest.json
lake env lean -DwarningAsError=true Solution.lean | tee audit.log
names=(Erdos709.one_third)
grep -Fx "'Erdos709.one_third' depends on axioms: [propext, Classical.choice, Quot.sound]" audit.log
for m in Core709 Fiber709 Lift709 Patterns709 Hall709 Residue709 Paths709 Cube709 Product709 Sharp709 Collision709 Fifth709 Gcd709 Divisor709 Moment709 TwoFifths709 Counts709 Center709 Aggregate709 Prune709 ThirdBand709 OneThird709 Solution; do
  lake env leanchecker "$m"
  echo "Replayed $m"
done
sed 's/2\*b < 5\*a/2*b ≤ 5*a/' TwoFifths709.lean > Endpoint.lean
if lake env lean Endpoint.lean > endpoint.log 2>&1; then exit 1; fi
grep -Ei "type mismatch" endpoint.log
sed 's/b < 3\*a/b ≤ 3*a/' OneThird709.lean > ThirdEndpoint.lean
if lake env lean ThirdEndpoint.lean > third-endpoint.log 2>&1; then exit 1; fi
grep -Ei 'type mismatch' third-endpoint.log

rm -f Endpoint.lean ThirdEndpoint.lean
