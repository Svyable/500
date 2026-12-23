#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
cp Base.lean Packing.lean Geometry.lean Reverse.lean Unique.lean 21.txt generate.py trace.py check.py unique.py replay.py "$work/"
cd "$work"
python3 -O unique.py
python3 -O replay.py 4 21.txt
python3 generate.py
if grep -nE '\b(sorry|admit|native_decide|axiom|unsafe)\b' *.lean; then exit 1; fi
export LEAN_PATH=.
lean --version | grep 'version 4.36.0'
check_module() {
  local module="$1"
  lean -DwarningAsError=true -o "$module.olean" "$module.lean" | tee "$module.audit"
  leanchecker "$module"
  echo "Replay passed $module"
}
export -f check_module
for module in Base Packing Labels Trace Geometry Reverse; do check_module "$module"; done
seq 0 47 | xargs -P "${JOBS:-2}" -I{} bash -euo pipefail -c 'check_module Block{}'
check_module Bound
check_module Unique
for name in e21_5 shifted_bound e21_5_unique; do
  grep -Fx "'K21.$name' depends on axioms: [propext, Classical.choice, Quot.sound]" Bound.audit Unique.audit
done
