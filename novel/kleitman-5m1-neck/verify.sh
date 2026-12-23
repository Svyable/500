#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
python3 check_count.py
python3 -O check_count.py
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
cp ../kleitman-e21-5/Base.lean ../kleitman-e26-5/General.lean AllM.lean "$work/"
cd "$work"
if grep -nE '\b(sorry|admit|native_decide|axiom|unsafe)\b' AllM.lean; then exit 1; fi
export LEAN_PATH=.
lean --version | grep 'version 4.36.0'
for module in Base General AllM; do
  lean -DwarningAsError=true -o "$module.olean" "$module.lean" | tee "$module.audit"
  leanchecker "$module"
  echo "Replay passed $module"
done
for name in Pq_no5 Pq_pattern value_and_unique_of_neck value_and_unique_iff_neck; do
  grep -Fx "'K5AllM.$name' depends on axioms: [propext, Classical.choice, Quot.sound]" AllM.audit
done
echo "kleitman-5m1-neck verified"
