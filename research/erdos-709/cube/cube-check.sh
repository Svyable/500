#!/usr/bin/env bash
set -euo pipefail
export LEAN_PATH="$PWD:${LEAN_PATH:-}"
modules=(Residue709 Paths709 Cube709 Product709 Sharp709 Collision709 Fifth709 Gcd709 Divisor709 Moment709 TwoFifths709 Counts709 Center709 Aggregate709 Prune709 ThirdBand709 OneThird709)
if grep -nE '\b(sorry|admit|native_decide|axiom|sorryAx)\b' "${modules[@]/%/.lean}"; then exit 1; fi
: > cube.log
for m in "${modules[@]}"; do
  lean -DwarningAsError=true -o "$m.olean" "$m.lean" | tee -a cube.log
  leanchecker "$m"
  echo "Kernel replay passed for $m"
done
for t in shift_energy matching_of_energy matching_of_cap separated product_energy obstruction average_cube band_cap sharp_band off_sq band_matching collision_bound collision_matching works_of_gcd_sums divisor_power collision_moment moment_scale two_fifths aggregate Pruned.survival third_matching third_scale one_third; do
  grep -Fx "'Erdos709.$t' depends on axioms: [propext, Classical.choice, Quot.sound]" cube.log
done
cat > Negative.lean <<'LEAN'
module
import Sharp709
open Finset
-- Closing the lower endpoint admits 3,4,6 for M=6, k=2 and z=12.
example : ((Icc 3 6).filter fun d : ℕ => d ∣ 12).card ≤ 2 := by decide
LEAN
if lean Negative.lean > negative.log 2>&1; then exit 1; fi
grep -F 'decide` proved that the proposition' negative.log
grep -F 'is false' negative.log
# Weakening the strict exponent comparison must break the slope step.
sed 's/2\*b < 5\*a/2*b ≤ 5*a/' TwoFifths709.lean > Endpoint.lean
if lean Endpoint.lean > endpoint.log 2>&1; then exit 1; fi
grep -Ei "type mismatch" endpoint.log
sed 's/b < 3\*a/b ≤ 3*a/' OneThird709.lean > ThirdEndpoint.lean
if lean ThirdEndpoint.lean > third-endpoint.log 2>&1; then exit 1; fi
grep -Ei 'type mismatch' third-endpoint.log
