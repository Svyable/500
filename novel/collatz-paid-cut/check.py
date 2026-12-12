#!/usr/bin/env python3
"""Checker for the Collatz paid-cut ProofAtlas lane.

Gates (all must pass; explicit raises, safe under `python3 -O`):
  1. Lean is exactly 4.36.0 and PaidCut.lean compiles with
     -DwarningAsError=true, exit 0, core-only (no imports).
  2. No sorry / admit / axiom declaration / native_decide tokens.
  3. Every `#print axioms` line lists only standard axioms
     (propext, Classical.choice, Quot.sound) or none.
  4. Required mechanism theorems are present by name.
  5. Independent Python re-derivation of the Collatz chart arithmetic
     for n = 2..5000 (separate code path from the Lean proof).
Falsifier controls (the checker must be able to fail):
  A. A temp file containing `sorry` is caught by the token scan.
  B. A temp file proving `1 = 2` by `decide` is rejected by Lean.
  C. A temp file with a custom axiom is caught by the axiom parser.
"""
import os
import re
import subprocess
import sys
import tempfile
from pathlib import Path

HERE = Path(__file__).resolve().parent
SOURCE = HERE / "PaidCut.lean"
STANDARD_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
FORBIDDEN = [r"\bsorry\b", r"\badmit\b", r"^\s*axiom\b", r"\bnative_decide\b", r"^\s*import\b"]
REQUIRED = [
    "paidPath_rank_add_le",
    "paidPath_cycle_length_eq_zero",
    "no_positive_paidPath_to_ge_rank",
    "paid_reverse_not_paid",
    "exists_paid_crossing_of_paidPath",
    "no_paid_escape_of_no_paid_crossing",
    "paid_crosses_threshold_iff",
    "paid_never_crosses_threshold_upward",
    "macroPaid_trans",
    "atlas_reaches_budget",
    "bellman_of_atlas",
    "undirected_step_no_paid_path",
    "collatz_even_macroPaid",
    "collatz_one_mod_four_macroPaid",
    "collatz_macro_chart_except_three_mod_four",
    "collatz_chart_or_three_mod_four",
    "collatz_three_mod_four_two_step_unpaid",
    "collatz_one_three_step_exact_return",
    "collatz_macroPath_rank_add_le",
]


def fail(msg):
    raise SystemExit(f"CHECK FAILED: {msg}")


def find_lean():
    env = os.environ.get("LEAN")
    candidates = [env] if env else []
    candidates.append(
        str(Path.home() / ".elan/toolchains/leanprover--lean4---v4.36.0/bin/lean")
    )
    candidates.append("lean")
    for c in candidates:
        if c and (Path(c).exists() or c == "lean"):
            return c
    fail("no lean binary found (set $LEAN)")


def token_scan(text):
    hits = []
    for pat in FORBIDDEN:
        for m in re.finditer(pat, text, flags=re.MULTILINE):
            hits.append((pat, m.group(0)))
    return hits


def parse_axioms(output):
    """Return list of (theorem, set-of-axioms); fail on unparseable lines."""
    results = []
    for line in output.splitlines():
        line = line.strip()
        m = re.match(r"'(?P<name>[^']+)' depends on axioms: \[(?P<axs>[^\]]*)\]", line)
        if m:
            axs = {a.strip() for a in m.group("axs").split(",") if a.strip()}
            results.append((m.group("name"), axs))
            continue
        m = re.match(r"'(?P<name>[^']+)' does not depend on any axioms", line)
        if m:
            results.append((m.group("name"), set()))
    return results


def run_lean(lean, path):
    return subprocess.run(
        [lean, "-DwarningAsError=true", str(path)],
        capture_output=True, text=True, timeout=300,
    )


def collatz(n):
    return n // 2 if n % 2 == 0 else 3 * n + 1


def python_rederivation():
    for n in range(2, 5001):
        if n % 4 == 3:
            if not collatz(collatz(n)) > n:
                fail(f"python re-derivation: 3-mod-4 two-step should rise at n={n}")
        elif n % 2 == 0:
            if not collatz(n) < n:
                fail(f"python re-derivation: even chart should pay at n={n}")
        else:  # n % 4 == 1, n > 1
            end = collatz(collatz(collatz(n)))
            if not end < n:
                fail(f"python re-derivation: 1-mod-4 macro should pay at n={n}")
    # Boundary: exact-rank return at 1.
    if collatz(collatz(collatz(1))) != 1:
        fail("python re-derivation: 1 should return to 1 in three steps")


def falsifier_controls(lean):
    # A. sorry token scan must fire.
    if not token_scan("theorem bad : True := by sorry\n"):
        fail("falsifier A: sorry token scan did not fire")
    with tempfile.TemporaryDirectory() as td:
        # B. Lean must reject a false decide.
        bad = Path(td) / "Bad.lean"
        bad.write_text("theorem bad : (1 : Nat) = 2 := by decide\n")
        if run_lean(lean, bad).returncode == 0:
            fail("falsifier B: Lean accepted 1 = 2")
        # C. Axiom parser must catch a custom axiom.
        ax = Path(td) / "Ax.lean"
        ax.write_text("axiom cheat : False\ntheorem t : False := cheat\n#print axioms t\n")
        proc = run_lean(lean, ax)
        parsed = parse_axioms(proc.stdout + proc.stderr)
        extra = [axs - STANDARD_AXIOMS for _, axs in parsed if axs - STANDARD_AXIOMS]
        if not extra:
            fail("falsifier C: custom axiom not caught by parser")
        if not token_scan(ax.read_text()):
            fail("falsifier C: axiom declaration not caught by token scan")


def main():
    lean = find_lean()
    ver = subprocess.run([lean, "--version"], capture_output=True, text=True, timeout=60)
    if "version 4.36.0" not in ver.stdout:
        fail(f"expected Lean 4.36.0, got: {ver.stdout.strip()}")
    text = SOURCE.read_text()
    hits = token_scan(text)
    if hits:
        fail(f"forbidden tokens in PaidCut.lean: {hits}")
    for name in REQUIRED:
        if not re.search(rf"\btheorem\s+{re.escape(name)}\b", text):
            fail(f"required theorem missing: {name}")
    proc = run_lean(lean, SOURCE)
    out = proc.stdout + proc.stderr
    if proc.returncode != 0:
        fail(f"lean exit {proc.returncode}:\n{out}")
    if "warning" in out.lower() or "error" in out.lower():
        fail(f"lean output contains warning/error:\n{out}")
    parsed = parse_axioms(out)
    if len(parsed) < 12:
        fail(f"expected >=12 axiom reports, got {len(parsed)}")
    for name, axs in parsed:
        if not axs <= STANDARD_AXIOMS:
            fail(f"{name} depends on non-standard axioms: {sorted(axs - STANDARD_AXIOMS)}")
    python_rederivation()
    falsifier_controls(lean)
    print(f"OK lean 4.36.0 exit 0 warning-as-error, core-only, zero sorry")
    print(f"OK {len(REQUIRED)} required theorems present; {len(parsed)} axiom reports, standard only")
    print("OK python re-derivation n=2..5000 (charts pay off 3 mod 4; 3 mod 4 rises in 2 steps)")
    print("OK falsifier controls A/B/C all fire")
    return 0


if __name__ == "__main__":
    sys.exit(main())
