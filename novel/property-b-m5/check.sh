#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
lean --version
if grep -nE '\b(sorry|admit|native_decide|axiom)\b' *.lean; then exit 1; fi
audit=$(mktemp)
trap 'rm -f "$audit"' EXIT
lean -DwarningAsError=true PropertyB5.lean | tee "$audit"
for name in m5_le_51 forcesMono_iff; do
  grep -Fqx "'ProofAtlas500.PropertyB.$name' depends on axioms: [propext, Classical.choice, Quot.sound]" "$audit"
done
for f in TemplateReduction AntipodalOptimality; do
  lean -DwarningAsError=true "$f.lean"
done
echo "property-b-m5: ok"
