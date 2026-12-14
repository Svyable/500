#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
mkdir "$work/data"
cp data/core{22,25,28,31,34,37,40}.json "$work/data/"
cp {Lower,Compression,Blocks,Upper,E19,Blocks25,Range,Transition}.lean emit_core.py "$work/"
cd "$work"
export LEAN_PATH=.
lean --version | grep -F 'version 4.36.0,'
for n in 22 25 28 31 34 37 40; do python3 emit_core.py "$n"; done
if grep -nE '\b(sorry|admit|axiom|native_decide|sorryAx|unsafe)\b' *.lean; then exit 1; fi
for m in Lower Compression Blocks Upper E19 Blocks25 Range Core22 Core25 Core28 Core31 Core34 Core37 Core40 Transition; do
  echo "Checking $m"
  lean -j1 -DElab.async=false -DwarningAsError=true -o "$m.olean" "$m.lean" | tee "$m.log"
done
for name in attain beaten exact_range transition; do
  grep -Fx "'EK19.Line.$name' depends on axioms: [propext, Classical.choice, Quot.sound]" ./*.log
done
