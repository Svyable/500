#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
export PATH="$HOME/.elan/bin:$PATH"
if grep -nE '\b(sorry|admit|native_decide|axiom)\b' Tail.lean; then exit 1; fi
audit=$(mktemp); trap 'rm -f "$audit"' EXIT
lean +leanprover/lean4:v4.36.0 -DwarningAsError=true Tail.lean | tee "$audit"
for name in target_arithmetic pattern_counts scaled_target_h5 slack_step dual_bound_step pair_not_both_large matching_not_all_large; do
  grep -E "'ProofAtlas500.MatchingR8Tail.$name' (does not depend on any axioms|depends on axioms: \[(propext|Classical.choice|Quot.sound)(, (propext|Classical.choice|Quot.sound))*\])" "$audit" >/dev/null
  echo "axioms ok: $name"
done
python3 -O check.py
python3 check.py >/dev/null && echo "plain python3 check ok"
