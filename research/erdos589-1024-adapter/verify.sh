#!/usr/bin/env bash
set -euo pipefail
bash prepare.sh
lake build Erdos1024 Erdos589Sublinear Erdos589Midpoint Erdos589Ratio
for m in Erdos589Adapter Erdos1024Lower Erdos1024Upper Erdos1024 Erdos589Sublinear Erdos589Midpoint Erdos589Ratio; do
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
    "ratio_extraction", "ratio_growth", "ratio_pressure", "grid_barrier"))
expected.add("Erdos1024.erdos_1024")
expected.add("Erdos589.erdos_589.variants.furedi_lower_bound")
found = re.findall(r"'([\w.]+)' depends on axioms: \[([^\]]+)\]", Path("build.log").read_text())
if expected != {n for n, _ in found}:
    raise SystemExit(f"unexpected audit list {found}")
for name, axioms in found:
    if not set(map(str.strip, axioms.split(","))) <= {"propext", "Classical.choice", "Quot.sound"}:
        raise SystemExit(f"{name}: {axioms}")
PY
for m in Erdos589Adapter Erdos1024Lower Erdos1024Upper Erdos1024 Erdos589Sublinear Erdos589Midpoint Erdos589Ratio; do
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
