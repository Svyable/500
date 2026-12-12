#!/usr/bin/env python3
"""Checker for the Erdos 460 cumulative-deficit lane.

Positive controls: rough forcing, pairwise-coprime offsets, owner
uniqueness, telescope inequality on simulated ledgers, Lean build.
Negative/falsifier controls: raw harmonic deficit is linear (dead
potential), per-block gain alone has no positive floor, and the
weakened rough claim p >= a via a0 = 0 is false.
Boundary controls: p = a with ai >= 1 never blocks; p = a via a0 can;
d = 1 (a = n - 1) is always forced; smallest n.

No bare asserts: every check raises explicitly, so `python3 -O` is safe.
"""
import math
import pathlib
import random
import re
import subprocess
import sys

HERE = pathlib.Path(__file__).resolve().parent
STANDARD_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}


def require(cond, msg):
    if not cond:
        raise SystemExit(f"FAIL: {msg}")


def greedy_anchored(n):
    """Selected a in [1, n): a0 = 0 imposes gcd(n-a, n) = 1; earlier
    selected offsets impose pairwise coprimality of offsets d = n-a."""
    sel, offsets = [], []
    for a in range(1, n):
        d = n - a
        if math.gcd(d, n) == 1 and all(math.gcd(d, e) == 1 for e in offsets):
            sel.append(a)
            offsets.append(d)
    return sel


def least_prime_factor(m):
    if m < 2:
        return None
    p = 2
    while p * p <= m:
        if m % p == 0:
            return p
        p += 1 if p == 2 else 2
    return m


def is_rough(n, a):
    """All prime factors of n-a exceed a (vacuously true for n-a = 1)."""
    lpf = least_prime_factor(n - a)
    return lpf is None or lpf > a


def dyadic(n, sel):
    rows, k = [], 0
    selset = set(sel)
    while (1 << k) < n:
        lo, hi = 1 << k, min(1 << (k + 1), n)
        gain = sum(1 / a for a in range(lo, hi) if a in selset)
        harm = sum(1 / a for a in range(lo, hi))
        rows.append((k, lo, hi, gain, harm - gain))
        k += 1
    return rows


def main():
    # ---- positive controls -------------------------------------------
    for n in range(3, 301):
        sel = greedy_anchored(n)
        selset = set(sel)
        offsets = [n - a for a in sel]
        for a in range(1, n):
            if is_rough(n, a):
                require(a in selset, f"rough a={a} not selected, n={n}")
        for i, d1 in enumerate(offsets):
            for d2 in offsets[i + 1:]:
                require(math.gcd(d1, d2) == 1,
                        f"offsets not coprime n={n}: {d1},{d2}")
        # owner uniqueness: no prime divides two selected offsets
        owners = {}
        for d in offsets:
            m, p = d, 2
            while p * p <= m:
                if m % p == 0:
                    require(p not in owners, f"owner {p} reused, n={n}")
                    owners[p] = d
                    while m % p == 0:
                        m //= p
                p += 1 if p == 2 else 2
            if m > 1:
                require(m not in owners, f"owner {m} reused, n={n}")
                owners[m] = d
        require(n - 1 in selset, f"a=n-1 (d=1) not forced, n={n}")

    # telescope on simulated ledgers satisfying the step payment
    rng = random.Random(460)
    for _ in range(200):
        c = rng.randint(1, 5)
        m = rng.randint(0, 40)
        D = [rng.randint(0, 9)]
        g = []
        for _k in range(m):
            gain = rng.randint(0, 9)
            # choose D next so D_k + c <= D_{k+1} + gain holds
            D.append(max(0, D[-1] + c - gain + rng.randint(0, 3)))
            g.append(gain)
        require(D[0] + m * c <= D[m] + sum(g), "telescope violated")

    # ---- negative / falsifier controls -------------------------------
    # (1) Step hypothesis is necessary: a ledger that never pays
    #     violates the telescope conclusion.
    D, g, c, m = [0] * 11, [0] * 10, 1, 10
    require(not (D[0] + m * c <= D[m] + sum(g)),
            "non-paying ledger should violate telescope")

    # (2) Per-block gain alone has no positive floor: n=100, block
    #     a in [4,8) gains exactly 0. Gain must be paired with a
    #     potential; it cannot carry the payment by itself.
    rows100 = dyadic(100, greedy_anchored(100))
    require(any(abs(r[3]) < 1e-12 for r in rows100),
            "expected a zero-gain dyadic block at n=100")

    # (3) Raw harmonic deficit H - S is a DEAD potential: it grows
    #     linearly per block (~0.59), not sublinearly, while gain is
    #     ~0.09-0.11 per block. Any working potential must differ.
    n = 5000
    sel = greedy_anchored(n)
    rows = dyadic(n, sel)
    mid = [r for r in rows if 4 <= r[0] <= 11]
    gain_per_block = sum(r[3] for r in mid) / len(mid)
    deficit_per_block = sum(r[4] for r in mid) / len(mid)
    require(0.05 < gain_per_block < 0.15,
            f"gain/block out of expected band: {gain_per_block}")
    require(deficit_per_block > 0.45,
            f"raw deficit/block should be linear-large: {deficit_per_block}")
    S = sum(1 / a for a in sel)
    f = sum(1 / a for a in sel if is_rough(n, a))
    require(f <= S, "rough sub-sum exceeds total")
    require(f > 0.75 * S, "rough forced mass should dominate S at n=5000")

    # (4) Weakened rough claim via a0 is FALSE at p = a: n=6, a=3,
    #     d=3, p=3 divides n, so a=3 is blocked. Strict p > a is sharp.
    require(3 not in greedy_anchored(6), "n=6,a=3 should be blocked")
    require((6 - 3) % 3 == 0 and 6 % 3 == 0, "boundary example arithmetic")

    # ---- boundary controls -------------------------------------------
    # p = a with an earlier term ai >= 1 can never block (brute force
    # the exact hypotheses of rough_not_blocked_by_earlier at p = a).
    for a in range(2, 60):
        for ai in range(1, a):
            for d in range(1, 200):
                di = d + (a - ai)
                require(not (d % a == 0 and di % a == 0),
                        f"p=a blocker exists a={a} ai={ai} d={d}")
    # smallest cases
    require(greedy_anchored(3) == [1, 2], f"n=3 greedy: {greedy_anchored(3)}")
    require(greedy_anchored(4) == [1, 3], f"n=4 greedy: {greedy_anchored(4)}")

    # ---- Lean core: exit 0, zero sorry, standard axioms only ---------
    lean_src = (HERE / "CumulativeDeficit.lean").read_text()
    require("sorry" not in lean_src,
            "sorry token present in Lean source")
    require("import" not in lean_src, "core-only violated: import present")
    lean = pathlib.Path.home() / (
        ".elan/toolchains/leanprover--lean4---v4.36.0/bin/lean")
    require(lean.exists(), f"Lean 4.36 toolchain not found at {lean}")
    proc = subprocess.run([str(lean), "CumulativeDeficit.lean"],
                          cwd=HERE, capture_output=True, text=True)
    require(proc.returncode == 0,
            f"lean exit {proc.returncode}\n{proc.stdout}\n{proc.stderr}")
    axiom_lines = re.findall(r"depends on axioms: \[([^\]]*)\]", proc.stdout)
    require(len(axiom_lines) == 7,
            f"expected 7 axiom reports, got {len(axiom_lines)}")
    for line in axiom_lines:
        axioms = {a.strip() for a in line.split(",") if a.strip()}
        require(axioms <= STANDARD_AXIOMS, f"non-standard axioms: {axioms}")
        require("sorryAx" not in axioms, "sorryAx present")

    print(f"n=5000: |sel|={len(sel)} S={S:.4f} rough f={f:.4f} "
          f"gain/block(k=4..11)={gain_per_block:.4f} "
          f"raw-deficit/block={deficit_per_block:.4f}")
    print("dyadic rows n=5000 (k, [lo,hi), gain, deficit-inc):")
    for k, lo, hi, gain, deficit in rows:
        print(f"  k={k:2d} [{lo:5d},{hi:5d}) gain={gain:.4f} "
              f"deficit-inc={deficit:.4f}")
    print("PASS: positive + falsifier + boundary controls; "
          "Lean 4.36 exit 0, zero sorry, standard axioms only.")
    return 0


if __name__ == "__main__":
    sys.exit(main())
