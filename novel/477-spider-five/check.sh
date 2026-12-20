#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
lean --version | grep -F 'version 4.36.0,'
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
export LEAN_PATH="$work"
if grep -En '\b(sorry|admit|axiom|constant|native_decide|sorryAx|unsafe|implemented_by)\b' *.lean; then exit 1; fi
for m in Spider Extend Rotate Main; do
  lean -DwarningAsError=true -o "$work/$m.olean" "$m.lean"
  leanchecker --verbose "$m"
done
lean -DwarningAsError=true --stdin <<'EOF' | tee "$work/check"
import Main
open SpiderFive
example (k : Nat) (hk : 0 < k) (v : Option (Fin k × Fin 5)) :
    ∃ r f, Graceful k r f ∧ label r f v = 0 ∧
      (∀ x, x ≤ 5*k → ∃ u : Vertex k, label r f u = x) ∧
      (∀ x, 0 < x → x ≤ 5*k → ∃ i, i < k ∧ ∃ d, atD (edges r (f i)) d = x) :=
  zeroRotatable k hk v
#print axioms SpiderFive.zeroRotatable
EOF
grep -Fxq "'SpiderFive.zeroRotatable' depends on axioms: [propext, Classical.choice, Quot.sound]" "$work/check"
# Duplicate the label 0 on the first outer leg. Its certificate must fail.
sed 's/5\*n+10, 1, 5\*n+9/5*n+10, 0, 5*n+9/' Rotate.lean > "$work/Bad.lean"
! cmp -s Rotate.lean "$work/Bad.lean" || exit 1
if lean --root="$work" "$work/Bad.lean" > "$work/bad" 2>&1; then exit 1; fi
grep -q 'omega could not prove\|unsolved goals\|tactic.*failed' "$work/bad"
echo 'PASS including rejected duplicate label'
