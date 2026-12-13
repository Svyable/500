#!/usr/bin/env bash
set -euo pipefail
ulimit -s 65536
export LEAN_NUM_THREADS=1
scratch=$(mktemp -d)
trap 'rm -rf "$scratch"' EXIT
{
  echo 'import Switch'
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
  for name in Entries.apply Entries.reverse Block.bound Block.openEnd Block.det \
      Piece.join orient Linked.extract Linked.advance seed13 \
      linked_residue Linked.iterate tower_formula Linked.all_levels cutoff \
      escape no_relink continuation_iff first_identity second_identity \
      double_seven switch_family; do
    echo "#print axioms ProofAtlas500.Asymmetric.$name"
  done
} > "$scratch/Check.lean"
lean -DwarningAsError=true "$scratch/Check.lean" | tee "$scratch/log"
python3 - "$scratch" <<'PY'
from pathlib import Path
import sys
root = Path(sys.argv[1])
names = [line.split()[-1] for line in (root / "Check.lean").read_text().splitlines()[1:]]
reports = (root / "log").read_text().splitlines()
if len(set(names)) != 66:
    raise SystemExit("unexpected audit count")
pure = {"Block.openEnd", "seed13"}
prop = {"Entries.apply", "Entries.reverse", "Piece.join", "tower_formula"}
for name in names:
    short = name.removeprefix("ProofAtlas500.Asymmetric.")
    if short in pure:
        result = f"'{name}' does not depend on any axioms"
    elif short in prop:
        result = f"'{name}' depends on axioms: [propext]"
    else:
        result = f"'{name}' depends on axioms: [propext, Classical.choice, Quot.sound]"
    if result not in reports:
        raise SystemExit("unexpected or missing axiom report for " + name)
print("All 66 standard-axiom checks passed")
PY
for module in Zaremba Audit FCBridge LocalLift Transfer Solution Asymmetric Residues Escape Switch; do
  leanchecker --verbose "$module"
done
echo "All ten kernel replays passed"
