#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
cp {Lower,Compression,Blocks,Upper,E19,Blocks25,E25}.lean generate25.py group25.py "$work"
cd "$work"
export LEAN_PATH=. OPENBLAS_NUM_THREADS=1
lean --version | grep -F 'version 4.36.0,'
python3 generate25.py
python3 group25.py
if grep -nE '\b(sorry|admit|axiom|native_decide|sorryAx|unsafe)\b' *.lean; then exit 1; fi
for m in Lower Compression Blocks Upper E19 Blocks25 Upper25 E25; do
  echo "Checking $m"
  lean -j1 -DElab.async=false -DwarningAsError=true -o "$m.olean" "$m.lean" | tee "$m.log"
done
grep -Fx "'EK19.Big.e25' depends on axioms: [propext, Classical.choice, Quot.sound]" E25.log
