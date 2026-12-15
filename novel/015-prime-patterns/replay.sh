#!/usr/bin/env bash
# Run with the pinned Lean on PATH and Mathlib on LEAN_PATH.
set -euo pipefail
ulimit -s 65536
bin="$(lean --print-prefix)/bin"
modules=(ElementaryStatements Completion Patterns Window Atlas Rigid Intervals Gain Incidence Bitmap Phase Dense Frontier Interior Audit)
mapfile -t names < <(sed -n 's/^#print axioms //p' Audit.lean)
test "${#names[@]}" -eq 64
for mod in "${modules[@]}"; do
  "$bin/leanchecker" --verbose "$mod"
done
"$bin/leanexport" "${modules[@]}" -- "${names[@]}" > terms.jsonl
test -s terms.jsonl
"$bin/leanchecker" --from-export terms.jsonl
"$bin/lean4lean" --import terms.jsonl
echo "Kernel replay and Lean4Lean passed for the exported declarations."
