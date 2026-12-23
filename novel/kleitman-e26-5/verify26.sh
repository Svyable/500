#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
python3 -O unique.py
python3 -O replay.py 5 26.txt
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
mkdir "$work/out"
cp ../kleitman-e21-5/Base.lean General.lean Unique26.lean "$work/out/"
python3 specialize.py
cp Base26.lean Packing26.lean generate26.py trace26.py 26.txt "$work/out/"
cd "$work/out"
python3 generate26.py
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
for module in Base General Base26 Packing26 Labels Trace; do check_module "$module"; done
seq 0 264 | xargs -P "${JOBS:-3}" -I{} bash -euo pipefail -c 'check_module Block{}'
check_module Bound
check_module Unique26
for name in K21.General.reduce K26.e26_5 K26.shifted_bound K26.e26_5_unique; do
  grep -Fx "'$name' depends on axioms: [propext, Classical.choice, Quot.sound]" General.audit Bound.audit Unique26.audit
done
