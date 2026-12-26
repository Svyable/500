#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
python3 check_count.py
python3 -O check_count.py
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
cp ../kleitman-e21-5/Base.lean General2.lean AllM2.lean "$work/"
cd "$work"
if grep -nE "\b(sorry|admit|native_decide|axiom|unsafe)\b" General2.lean AllM2.lean; then exit 1; fi
export LEAN_PATH=.
lean --version | grep 'version 4.36.0'
for module in Base General2 AllM2; do
  lean -DwarningAsError=true -o "$module.olean" "$module.lean" | tee "$module.audit"
  leanchecker "$module"
  echo "Replay passed $module"
done
for name in P2_no5 P2_pattern value_and_unique_of_neck value_and_unique_iff_neck; do
  grep -Fx "'K5AllM2.$name' depends on axioms: [propext, Classical.choice, Quot.sound]" AllM2.audit
done
grep -Fx "'K22.General.reduce' depends on axioms: [propext, Classical.choice, Quot.sound]" General2.audit
echo "kleitman-5m2-neck verified"
