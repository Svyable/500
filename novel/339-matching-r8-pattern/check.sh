#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
export PATH="$HOME/.elan/bin:$PATH"
if grep -nE '\b(sorry|admit|native_decide|axiom)\b' Pattern.lean; then exit 1; fi
audit=$(mktemp); trap 'rm -f "$audit"' EXIT
lean +leanprover/lean4:v4.36.0 -DwarningAsError=true Pattern.lean | tee "$audit"
for name in target_arithmetic scaled_target sum_le_of_leList pair_not_both_large matching_not_all_large; do
  grep -E "'ProofAtlas500.MatchingR8.$name' (does not depend on any axioms|depends on axioms: \[(propext|Classical.choice|Quot.sound)(, (propext|Classical.choice|Quot.sound))*\])" "$audit" >/dev/null
  echo "axioms ok: $name"
done
python3 -O check_pattern.py
