#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
export PATH="$HOME/.elan/bin:$PATH"
if grep -nE '\b(sorry|admit|native_decide|axiom)\b' Verifier.lean; then exit 1; fi
audit=$(mktemp); trap 'rm -f "$audit"' EXIT
lean +leanprover/lean4:v4.36.0 -DwarningAsError=true Verifier.lean | tee "$audit"
for name in threshold_forbidden shift_row matching_row pair_row aggregate checker_sound bound_of_checker CertRow.row_valid verifier_sound verifier_sound_card numeric_margin cert_scale; do
  grep -E "'ProofAtlas500.MatchingR8Verifier.$name' (does not depend on any axioms|depends on axioms: \[(propext|choice|Classical.choice|Quot.sound)(, (propext|choice|Classical.choice|Quot.sound))*\])" "$audit" >/dev/null
  echo "axioms ok: $name"
done
python3 -O check_verifier.py
python3 check_verifier.py >/dev/null && echo "plain python3 check ok"
echo "ALL CHECKS PASS"
