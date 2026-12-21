#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
python3 unbounded_check.py
lean --version | grep -F 'version 4.36.0,'
work="$(mktemp -d)"
trap 'rm -rf "$work"' EXIT
if grep -nE '\b(sorry|admit|axiom|native_decide|sorryAx|unsafe|implemented_by)\b' Unbounded.lean; then
  exit 1
fi
lean -DwarningAsError=true -o "$work/Unbounded.olean" Unbounded.lean
LEAN_PATH="$work" leanchecker --verbose Unbounded
LEAN_PATH="$work" lean --stdin << 'EOF' | tee "$work/axioms.log"
import Unbounded
#print axioms UnboundedOmegaTwo.unbounded_facets
#print axioms UnboundedOmegaTwo.maximal_iff
#print axioms UnboundedOmegaTwo.pattern
#print axioms UnboundedOmegaTwo.forced
#print axioms UnboundedOmegaTwo.not_both
#print axioms UnboundedOmegaTwo.distinct
#print axioms UnboundedOmegaTwo.size
#print axioms UnboundedOmegaTwo.mark_least
#print axioms UnboundedOmegaTwo.family_works
EOF
for n in unbounded_facets maximal_iff pattern forced not_both distinct size mark_least family_works; do
  grep -Exq "'UnboundedOmegaTwo.$n' depends on axioms: \[propext, (Classical.choice, )?Quot.sound\]" "$work/axioms.log"
done
# Negative control: Lean must reject claiming both tiles at the same coordinate j work together.
if LEAN_PATH="$work" lean --stdin << 'EOF' >/dev/null 2>&1
import Unbounded
theorem bad : UnboundedOmegaTwo.Works 1 (fun _ => True) := by
  rw [UnboundedOmegaTwo.pattern]
  intro j ⟨_, _⟩
  exact False.elim (by trivial)
EOF
then
  echo "NEGATIVE CONTROL FAILED: corrupted theorem unexpectedly typechecked" >&2
  exit 1
fi
echo "ALL CHECKS PASSED (including leanchecker replay, axiom audit, and negative control)"

python3 six_check.py
python3 spectrum_check.py
if grep -nE '\b(sorry|admit|axiom|native_decide|sorryAx|unsafe|implemented_by)\b' Six.lean; then
  exit 1
fi
lean -DwarningAsError=true -o "$work/Six.olean" Six.lean
LEAN_PATH="$work" leanchecker --verbose Six
LEAN_PATH="$work" lean --stdin <<'EOF2' | tee "$work/six.log"
import Six
#print axioms UnboundedSix.unbounded_facets
#print axioms UnboundedSix.ladder
#print axioms UnboundedSix.rail_spectrum
#print axioms UnboundedSix.paired_spectrum
#print axioms UnboundedSix.rigidity
#print axioms UnboundedSix.reverse_inclusion
EOF2
for n in unbounded_facets ladder rail_spectrum paired_spectrum rigidity reverse_inclusion; do
  grep -Exq "'UnboundedSix.$n' depends on axioms: \[propext, (Classical.choice, )?Quot.sound\]" "$work/six.log"
done
