#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
export LEAN_PATH="$work:$LEAN_PATH"
if [[ "${1-}" != --built-parity ]]; then
  for module in Subplanes Completion Six Spread Parity; do
    lean -DwarningAsError=true -o "$work/$module.olean" "$module.lean"
  done
fi
if grep -nE '\b(sorry|admit|native_decide|axiom|sorryAx|ofReduceBool|trustCompiler)\b' \
    LocalEight.lean LocalSpreads.lean; then exit 1; fi
for module in LocalEight LocalSpreads; do
  lean -j1 -DwarningAsError=true -o "$work/$module.olean" "$module.lean" | tee -a "$work/log"
  leanchecker --verbose "$module"
done
for name in all_eight selected_eight no_pair_extension internal counterexample; do
  grep -Fxq "'ProofAtlas500.Plane12.LocalEight.$name' depends on axioms: [propext, Classical.choice, Quot.sound]" "$work/log"
done
python3 -O check_local.py
