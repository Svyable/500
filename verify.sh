#!/usr/bin/env bash
set -euo pipefail
lean --version | grep -F 'version 4.36.0'
modules=(SharpCore SharpAlgebra SharpAsymptotic SharpCompression SharpReflection SharpReduction SharpPrefix SharpOneSided SharpProduct SharpOrthant SharpFinite SharpNumber ImprovedNumber ImprovedSolution Gadget Bridge Solution)
if grep -nE '\b(sorry|admit|native_decide|axiom|unsafe)\b' "${modules[@]/%/.lean}"; then exit 1; fi
export LEAN_PATH=".:$LEAN_PATH"
for m in "${modules[@]}"; do
  lean -j2 -DwarningAsError=true -o "$m.olean" "$m.lean" | tee "$m.log"
  leanchecker --verbose "$m"
  echo "PASS $m"
done
for name in erdos539_sqrtlog_lower_nine support_projection finite_log_growth; do
  grep -Fx "'Erdos539Sharp.$name' depends on axioms: [propext, Classical.choice, Quot.sound]" ImprovedSolution.log
done
grep -Fx "'Erdos539.unrestricted_descent' depends on axioms: [propext, Classical.choice, Quot.sound]" Solution.log
