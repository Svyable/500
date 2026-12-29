#!/usr/bin/env bash
set -euo pipefail
lean --version | grep -F 'version 4.36.0'
modules=(SharpCore SharpPrefix SharpOneSided SharpProduct SharpOrthant Stars Forward Rate Lower Join Pay Upper Solution)
if grep -nE '\b(sorry|admit|native_decide|axiom|unsafe)\b' "${modules[@]/%/.lean}"; then exit 1; fi
export LEAN_PATH=".:$LEAN_PATH"
for m in "${modules[@]}"; do
  lean -j2 -DwarningAsError=true -o "$m.olean" "$m.lean" | tee "$m.log"
  leanchecker --verbose "$m"
  echo "PASS $m"
done
grep -Fx "'Orthant.dimension_profile' depends on axioms: [propext, Classical.choice, Quot.sound]" Solution.log
grep -Fx "'Erdos539Sharp.lower_uniform' depends on axioms: [propext, Classical.choice, Quot.sound]" Lower.log
grep -Fx "'Erdos539Sharp.Frame.construct' depends on axioms: [propext, Classical.choice, Quot.sound]" Upper.log
