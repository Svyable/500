#!/usr/bin/env bash
set -euo pipefail
mkdir -p .lake/build/lib/lean
export LEAN_PATH="$PWD/.lake/build/lib/lean:$LEAN_PATH"
audit=$(mktemp)
trap 'rm -f "$audit"' EXIT
for module in Zaremba Audit; do
  lean -DwarningAsError=true -o ".lake/build/lib/lean/$module.olean" "$module.lean" | tee -a "$audit"
done

require_standard() {
  grep -Fqx "'ProofAtlas500.$1' depends on axioms: [propext, Classical.choice, Quot.sound]" "$audit"
}
for name in recover Stable.bound Stable.fold column_bound binary_bound radical_all shulga \
    prime_powers eleven_all Stable.tower seven_towers eleven_towers no_fixed_center \
    center_capacity menu_capacity missed_odd_fold two_three mixed_towers seven47; do
  require_standard "Zaremba.$name"
done
for name in radical_exact eleven_exact five_exact; do
  require_standard "Audit.$name"
done
echo "All 22 axiom reports passed"

# Replay declarations over the imported environment with the Lean kernel.
# Separate processes and a larger stack keep the word certificates reproducible.
ulimit -s 65536
export LEAN_NUM_THREADS=1
leanchecker --verbose Zaremba
leanchecker --verbose Audit
echo "Kernel replays passed"
