#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
lean --version
if grep -nE '\b(sorry|admit|native_decide|axiom)\b' *.lean; then exit 1; fi
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
export LEAN_PATH="$work"
for module in Block Pairs Compress PropertyB5; do
  lean -j2 -DwarningAsError=true -o "$work/$module.olean" "$module.lean" | tee -a "$work/log"
done
for name in m5_le_51 forcesMono_iff listColouring_iff template_iff template_bound reduce_palette; do
  grep -Fqx "'ProofAtlas500.PropertyB.$name' depends on axioms: [propext, Classical.choice, Quot.sound]" "$work/log"
done
for module in Block Pairs Compress PropertyB5; do
  leanchecker --verbose "$module"
done
echo "property-b-m5: ok"
