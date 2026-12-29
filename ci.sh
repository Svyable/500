#!/usr/bin/env bash
set -euo pipefail
lake exe cache get $(grep -h '^public import Mathlib\.' *.lean | sed 's/^public import //' | sort -u)
lake env bash verify.sh
rm -f -- {Bounds,Solution,Challenge}.olean* {Bounds,Solution,Challenge}.ir
# Rebuild under Lake for the statement comparison and external checks.
prefix="$(lean --print-prefix)"
python3 - "$prefix" <<'PY'
import json,sys
cfg=json.load(open("comparator.json"))
cfg["external_kernels"]={"nanoda":[sys.argv[1]+"/bin/nanoda_bin"],"con-ron":[sys.argv[1]+"/bin/con-ron","--jobs=2"]}
json.dump(cfg,open("kernels.json","w"))
PY
lake comparator --config kernels.json | tee acceptance.log
grep -F 'nanoda kernel accepts the solution' acceptance.log
grep -F 'con-ron kernel accepts the solution' acceptance.log
cp Challenge.lean Original.txt
trap 'cp Original.txt Challenge.lean' EXIT
sed -i '/^theorem regular_resolution_envelope /s/(hh : 16 ≤ h) :/(hh : 16 ≤ h) (_extra : True) :/' Challenge.lean
if lake comparator --config comparator.json >negative.log 2>&1; then exit 1; fi
cat negative.log
grep -F "Challenge and solution theorem statement do not match: 'Fair.regular_resolution_envelope'" negative.log
cp Original.txt Challenge.lean
trap - EXIT
lake comparator --config comparator.json
git diff --exit-code -- '*.lean'
