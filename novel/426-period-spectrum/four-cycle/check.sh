#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
python3 ../four_check.py
lean --version | grep -F 'version 4.36.0,'
work="$(mktemp -d)"
trap 'rm -rf "$work"' EXIT
if grep -nE '\b(sorry|admit|axiom|native_decide|sorryAx|unsafe|implemented_by)\b' Four.lean; then exit 1; fi
lean -DwarningAsError=true -o "$work/Four.olean" Four.lean | tee "$work/log"
for n in counterexample pattern forced four distinct; do
  grep -Exq "'FourCycle.$n' depends on axioms: \[propext, (Classical.choice, )?Quot.sound\]" "$work/log"
done
LEAN_PATH="$work" leanchecker --verbose Four
