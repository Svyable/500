#!/usr/bin/env bash
# Run with lake env bash subplanes.sh after the Mathlib cache is available.
set -euo pipefail
cd "$(dirname "$0")"
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
if grep -nE '\b(sorry|admit|native_decide|axiom|sorryAx|ofReduceBool|trustCompiler)\b' Subplanes.lean ResidualDesign.lean Residual.lean; then
  exit 1
fi
lean -DwarningAsError=true -o "$tmp/Subplanes.olean" Subplanes.lean | tee "$tmp/log"
for name in ArcFamily.{moments,covered,rigidity,ten,cap_size,cap_identity,steiner,one_single,line_labels,labels_injective,missing_labels} \
            Design.{flat_meets,flat_pair,ten_subplanes,eleven_force_shared_line}; do
  grep -Fxq "'ProofAtlas500.Plane12.$name' depends on axioms: [propext, Classical.choice, Quot.sound]" "$tmp/log"
done
echo "All 15 subplane axiom checks passed."
export LEAN_PATH="$tmp:$LEAN_PATH"
lean -DwarningAsError=true -o "$tmp/Residual.olean" Residual.lean
lean -DwarningAsError=true -o "$tmp/ResidualDesign.olean" ResidualDesign.lean | tee "$tmp/bridge"
for name in Equations.{integral,four,unique,design} residual_shared_row; do
  grep -Fxq "'ProofAtlas500.Plane12Residual.$name' depends on axioms: [propext, Classical.choice, Quot.sound]" "$tmp/bridge"
done
echo "All five residual design axiom checks passed."
for module in Subplanes Residual ResidualDesign; do
  leanchecker --verbose "$module"
done
python3 -O equality.py
bash attack.sh --built-base
