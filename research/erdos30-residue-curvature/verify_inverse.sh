#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
export LEAN_PATH=.
lean -DwarningAsError=true -o RampLaw.olean RampLaw.lean
lean -DwarningAsError=true -o InverseRamp.olean InverseRamp.lean
leanchecker -v InverseRamp
sed 's/6\*curvature f 1 ≠/6*curvature f 1 =/' InverseRamp.lean > BadInverse.lean
trap 'rm -f BadInverse.lean bad-inverse.log' EXIT
if lean -DwarningAsError=true BadInverse.lean >bad-inverse.log 2>&1; then
  echo "False expiry equality passed" >&2; exit 1
fi
grep -q 'Tactic `decide` proved that the proposition' bad-inverse.log
python3 -O inverse_controls.py
