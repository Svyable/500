#!/usr/bin/env bash
set -euo pipefail
ulimit -s 65536
export LEAN_NUM_THREADS=1
scratch=$(mktemp -d)
trap 'rm -rf "$scratch"' EXIT
{
  echo 'import Solution'
  for name in recover Stable.bound Stable.fold column_bound binary_bound radical_all shulga \
      prime_powers eleven_all Stable.tower seven_towers eleven_towers no_fixed_center \
      center_capacity menu_capacity missed_odd_fold two_three mixed_towers seven47 \
      covered_bound covered_six four_primes; do
    echo "#print axioms ProofAtlas500.Zaremba.$name"
  done
  for name in radical_exact eleven_exact five_exact; do
    echo "#print axioms ProofAtlas500.Audit.$name"
  done
  for name in minmax_zero minmax_one minmax_six maxPartialQuotient_le_iff minmax_le_iff \
      spectrum_eq_five_iff maxminmax_le_iff maxminmax_lt_top_iff maxminmax_eq_five_iff; do
    echo "#print axioms ZarembaConjecture.$name"
  done
  echo '#print axioms ProofAtlas500.Transfer.descend'
  echo '#print axioms ProofAtlas500.LocalLift.simultaneous'
  for name in radical binary sharp_family remaining local_pairs large_multiples descent uniform_iff; do
    echo "#print axioms ProofAtlas500.Publication.$name"
  done
} > "$scratch/Check.lean"
lean -DwarningAsError=true "$scratch/Check.lean" | tee "$scratch/log"
python3 - "$scratch" <<'PY'
from pathlib import Path
import sys
root = Path(sys.argv[1])
names = [line.split()[-1] for line in (root / "Check.lean").read_text().splitlines()[1:]]
reports = (root / "log").read_text().splitlines()
if len(set(names)) != 44:
    raise SystemExit("unexpected audit count")
for name in names:
    result = f"'{name}' depends on axioms: [propext, Classical.choice, Quot.sound]"
    if result not in reports:
        raise SystemExit("unexpected or missing axiom report for " + name)
print("All 44 standard-axiom checks passed")
PY
for module in Zaremba Audit FCBridge LocalLift Transfer Solution; do
  leanchecker --verbose "$module"
done
echo "All six kernel replays passed"
