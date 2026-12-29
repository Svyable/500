#!/usr/bin/env bash
set -euo pipefail
lean --version | grep -F 'version 4.36.0'
modules=(Gadget Bridge VariableCore VariableWidth Tensor Solution)
if grep -nE '\b(sorry|admit|native_decide|axiom|unsafe)\b' "${modules[@]/%/.lean}"; then exit 1; fi
export LEAN_PATH=".:$LEAN_PATH"
for m in "${modules[@]}"; do
  lean -j2 -DwarningAsError=true -o "$m.olean" "$m.lean" | tee "$m.log"
  leanchecker --verbose "$m"
  echo "PASS $m"
done
grep -Fx "'Erdos539.sampling' depends on axioms: [propext, Classical.choice, Quot.sound]" Solution.log
