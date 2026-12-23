#!/usr/bin/env bash
set -euo pipefail
bash prepare.sh
lake build Erdos1024 Erdos589Sublinear Erdos589Midpoint Erdos589Ratio Erdos589Cubic Erdos589Sample Erdos589Grid Erdos589Escape Erdos589Linear Erdos589Book Erdos589Gap
for m in Erdos589Adapter Erdos1024Lower Erdos1024Upper Erdos1024 Erdos589Sublinear Erdos589Midpoint Erdos589Ratio Erdos589Cubic Erdos589Sample Erdos589Grid Erdos589Escape Erdos589Linear Erdos589Book Erdos589Gap; do
  lake env lean -DwarningAsError=true "$m.lean"
done | tee build.log
python3 - <<'PY'
import re
from pathlib import Path
expected = {"Erdos589Adapter." + t for t in (
    "two_mul_degree_le", "indep_lower", "donorIndep", "worst_case",
    "guaranteed", "linear_le_planar", "erdos_1024_lower", "erdos_1024_iff",
    "finite_upper", "small_independence")}
expected.update("Erdos589." + t for t in (
    "project", "planar_grid", "grid_transfer", "density_configuration",
    "sublinear_bound", "erdos_589.variants.sublinear"))
expected.update("Erdos589." + t for t in (
    "transfer", "midpoint_extraction", "skew_pressure", "skew_exponent",
    "exists_reflecting", "ternary_no_skew", "ternary_barrier",
    "ratio_extraction", "ratio_growth", "ratio_pressure", "grid_barrier",
    "cubic_product", "dense_long_triples", "sample_upper",
    "projected_counts", "grid_sample", "cube_cover_upper"))
expected.update("Erdos589.Grid." + t for t in (
    "reverse_sample", "Cap.sparse", "escape_many", "grid_log_barrier",
    "grid_barrier_five_sixths", "cover_barrier", "thinning_tail", "thinning_barrier",
    "thinning_power"))
expected.update("Erdos589.Linear." + t for t in (
    "simultaneous", "certificate_iff", "bigO_iff", "matching_iff", "pressure",
    "robust_of_cap", "profile_iff", "below_five_sixths_iff"))
expected.update("Erdos589.Book." + t for t in (
    "Dense.cap", "extract", "sandwich", "upper_iff", "order_iff",
    "matching_iff", "large_restrictions"))
expected.update("Erdos589.Book." + t for t in (
    "phase_cap", "obstruction", "sparse_gain", "vanishing", "no_fit", "strict_lower", "construct"))
expected.add("Erdos1024.erdos_1024")
expected.add("Erdos589.erdos_589.variants.furedi_lower_bound")
found = re.findall(r"'([\w.]+)' depends on axioms: \[([^\]]+)\]", Path("build.log").read_text())
if expected != {n for n, _ in found}:
    raise SystemExit(f"unexpected audit list {found}")
for name, axioms in found:
    if not set(map(str.strip, axioms.split(","))) <= {"propext", "Classical.choice", "Quot.sound"}:
        raise SystemExit(f"{name}: {axioms}")
PY
for m in Erdos589Adapter Erdos1024Lower Erdos1024Upper Erdos1024 Erdos589Sublinear Erdos589Midpoint Erdos589Ratio Erdos589Cubic Erdos589Sample Erdos589Grid Erdos589Escape Erdos589Linear Erdos589Book Erdos589Gap; do
  lake env leanchecker -v "$m"
done
python3 check_adapter.py
python3 -O check_adapter.py
# A single triple attains 2 deg = n - 1. Tightening by one must fail.
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
cat >"$tmp/TooStrong.lean" <<'LEAN'
import Erdos589Adapter
open Erdos589Adapter
example : 2 * degree ({({0, 1, 2} : Finset (Fin 3))} : Finset (Finset (Fin 3))) 0 ≤ 3 - 2 := by
  decide
LEAN
if lake env lean "$tmp/TooStrong.lean" >"$tmp/result" 2>&1; then
  echo "false bound accepted" >&2
  exit 1
fi
cat "$tmp/result"
grep -q 'proved that the proposition.*is false\|is false\|evaluated to false' "$tmp/result"
# Moving the third cubic label down by one must destroy the secant.
cat >"$tmp/Shift.lean" <<'LEAN'
import Erdos589Cubic
open Erdos589.Cubic
example : label 1 (back (0 : Fin 1) 0) - 1 =
    -label 1 (left (0 : Fin 1)) - label 1 (right (0 : Fin 1)) := by
  decide
LEAN
if lake env lean "$tmp/Shift.lean" >"$tmp/shift" 2>&1; then
  echo "shifted cubic label accepted" >&2
  exit 1
fi
cat "$tmp/shift"
grep -q 'is false' "$tmp/shift"
# Replacing the generator by a nonprimitive difference skips an interior point.
cat >"$tmp/GridSkip.lean" <<'LEAN'
import Erdos589Grid
open Erdos589.Grid
-- A direction (2,0,0) misses the intermediate point of a four-point line.
example : ∃ n : Fin 7, readInt (s := 3) n * 2 = 1 := by decide
LEAN
if lake env lean "$tmp/GridSkip.lean" >"$tmp/grid" 2>&1; then
  echo "nonprimitive direction accepted" >&2
  exit 1
fi
cat "$tmp/grid"
grep -q 'is false' "$tmp/grid"
# Replacing the nonsquare by one admits a third parameter residue.
cat >"$tmp/BadCap.lean" <<'LEAN'
import Erdos589Escape
-- With d = 1 the direction (1,1,0) is contained in the level zero surface.
example : ∀ m : Fin 3, m^2 - 1*m^2 = 0 → m = 0 ∨ m = 1 := by decide
LEAN
if lake env lean "$tmp/BadCap.lean" >"$tmp/cap" 2>&1; then
  echo "square coefficient accepted" >&2
  exit 1
fi
cat "$tmp/cap"
grep -q 'is false' "$tmp/cap"
# Residual sets can use all four vertices. Dropping the factor two
# from the comparison with the next binomial coefficient fails.
cat >"$tmp/BadResidual.lean" <<'LEAN'
import Erdos589Escape
example : 4 * Nat.choose 4 1 ≤ 2 * Nat.choose 4 2 := by decide
LEAN
if lake env lean "$tmp/BadResidual.lean" >"$tmp/residual" 2>&1; then
  echo "false residual comparison accepted" >&2
  exit 1
fi
cat "$tmp/residual"
grep -q 'is false' "$tmp/residual"
# At x = (0,1,2,3), rows 012 and 123 force 013. Removing 123
# leaves the height (0,0,0,1) as a counterexample to this implication.
cat >"$tmp/Row.lean" <<'LEAN'
import Erdos589Linear
open Erdos589.Linear
example (y : Height 4) (h : rule ![0,1,2,3] y (0,1,2))
    (g : rule ![0,1,2,3] y (1,2,3)) : rule ![0,1,2,3] y (0,1,3) := by
  norm_num [rule] at *
  linarith
LEAN
lake env lean -DwarningAsError=true "$tmp/Row.lean"
cat >"$tmp/DropRow.lean" <<'LEAN'
import Erdos589Linear
open Erdos589.Linear
example : rule (n := 4) ![0,1,2,3] ![0,0,0,1] (0,1,2) →
    rule (n := 4) ![0,1,2,3] ![0,0,0,1] (0,1,3) := by
  norm_num [rule]
LEAN
if lake env lean "$tmp/DropRow.lean" >"$tmp/drop" 2>&1; then
  echo "missing row accepted" >&2
  exit 1
fi
cat "$tmp/drop"
grep -q '⊢ False' "$tmp/drop"
# At t = 1 the log term vanishes on a singleton. Halving t forces
# the impossible inequality 1 ≤ 1/2 by Dense.cap.
cat >"$tmp/Singleton.lean" <<'LEAN'
import Erdos589Book
open Erdos589.Book LeanAportes.Furedi589 EuclideanGeometry
open scoped Classical
example : ¬ Dense ({0} : Finset Pt) (1/2) := by
  intro hh
  have h3 : NonCollinearFor 3 (({0} : Finset Pt) : Set Pt) := by
    intro A ha _ hc
    have h := Set.ncard_le_ncard ha (Finset.finite_toSet _)
    rw [Set.ncard_coe_finset, Finset.card_singleton, hc] at h
    omega
  have h := hh.cap (by norm_num) (show ({0} : Finset Pt) ⊆ {0} from fun _ h => h) h3
  norm_num at h
LEAN
lake env lean -DwarningAsError=true "$tmp/Singleton.lean"
# Without the nonconstant-label condition, three zero labels in
# one bucket pass the sum test and need not give a proper coloring.
cat >"$tmp/ConstantPhase.lean" <<'LEAN'
import Erdos589Gap
example : ∀ a b c : Fin 3, a.val + b.val + c.val = 0 →
    ¬ (a = b ∧ b = c) := by decide
LEAN
if lake env lean "$tmp/ConstantPhase.lean" >"$tmp/phase" 2>&1; then
  echo "constant labels excluded by the sum alone" >&2
  exit 1
fi
cat "$tmp/phase"
grep -q 'is false' "$tmp/phase"
