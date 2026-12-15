#!/usr/bin/env bash
# Independent Lean/core certificate for the trifference shortening gap.
set -euo pipefail
cd "$(dirname "$0")"

LEAN=(elan run leanprover/lean4:v4.36.0 lean)
if ! command -v elan >/dev/null 2>&1; then
  LEAN=("$HOME/.elan/bin/elan" run leanprover/lean4:v4.36.0 lean)
fi

"${LEAN[@]}" --version
test "$(cat lean-toolchain)" = "leanprover/lean4:v4.36.0"

for src in Shortening.lean HeavyDesign.lean; do
  echo "== compile $src: exact source, warningAsError, kernel =="
  if grep -nE '\b(sorry|admit|native_decide)\b|^[[:space:]]*axiom\b' "$src"; then
    echo "Admitted proof/custom axiom in $src" >&2
    exit 1
  fi
  output="audit-$src.txt"
  "${LEAN[@]}" -DwarningAsError=true "$src" | tee "$output"
  if grep -qE 'sorryAx|^.*error:' "$output"; then
    echo "Unacceptable proof/compilation output" >&2
    exit 1
  fi
  if grep -E "depends on axioms" "$output" |
      grep -vE '\[(propext|Classical\.choice|Quot\.sound)(, (propext|Classical\.choice|Quot\.sound))*\]$'; then
    echo "Axiom audit outside standard Lean allowances" >&2
    exit 1
  fi
done

grep -F "'TrifferenceShortening.shortened_trifferent'" audit-Shortening.lean.txt
grep -F "'TrifferenceShortening.kept_projection_injective'" audit-Shortening.lean.txt
grep -F "'TrifferenceShortening.two_kept_words_can_collapse'" audit-Shortening.lean.txt
grep -F "'TrifferenceHeavyDesign.heavy_incidence_feasible'" audit-HeavyDesign.lean.txt

python3 check_gap.py
python3 -O check_gap.py
echo "PASS: exact shortening/injection boundary and heavy-incidence witness"
