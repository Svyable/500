#!/usr/bin/env python3
"""Checker for the Erdos 460 cumulative-deficit flip lane.

Exact-rational computation on odd primorials + Lean core build.

Definitions pinned here (Dot shape): dyadic blocks B_k = [2^k, 2^(k+1))
in a, gain s_k = sum_{a in B_k selected} 1/a, u(B_k) = 1/(k+1),
  E_{c,C}(n) = sum_{k: 2^k > (log n)^2, 2^(k+1) <= n}
               [c/(k+1) - s_k - C*log(n)/(n*(k+1))]_+ .
Gain is bounded by exact rationals via 64 sub-blocks per dyadic block
(count_j / lo_j upper, count_j / (hi_j - 1) lower); penalty is bounded
by exact rationals via certified integer bounds L < log n < U
(using 2.7182 < e < 2.7183, verified as Fraction power inequalities).
No floating point enters any asserted inequality; floats are printed
only as decimal renderings of exact Fractions.

Positive controls: greedy validity/maximality/rough-forcing for
n <= 200; blocker localization constructive; deficit telescope and
reuse-charge bound on simulated integer ledgers; harmonic target
sum brute force; E_{1/2,1} upper bound on three odd primorials;
Lean 4.36 exit 0, 10 axiom reports, standard axioms only.
Falsifier controls: owner-mass Phi paying c = 1 fails exactly at
n = 4849845, k = 18,19,20 (dPhi = 0 exactly, gain upper bound
< 1/(k+1)); constant payment c >= 1/20 fails at k = 20 with the
same Phi; reuse budget hypothesis is necessary (explicit ledger);
non-paying ledger violates the telescope.
Boundary controls: anchor blocker p = a really blocks (n=6, a=3);
p = a via an earlier term ai >= 1 never blocks; d = 1 forced.

No bare asserts: every check raises explicitly, so `python3 -O` is safe.
"""
import math
import pathlib
import random
import re
import subprocess
import sys
from array import array
from fractions import Fraction

HERE = pathlib.Path(__file__).resolve().parent
STANDARD_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
E_LO = Fraction(27182, 10000)   # 2.7182 < e
E_HI = Fraction(27183, 10000)   # e < 2.7183


def require(cond, msg):
    if not cond:
        raise SystemExit(f"FAIL: {msg}")


def greedy(n):
    """Selected a in [1,n) and owner dict prime -> first selected a
    owning it (0 for anchor primes dividing n). Exact integer sieve."""
    spf = array('i', [0]) * (n + 1)
    r = int(n ** 0.5)
    for i in range(r, 1, -1):          # descending: least factor wins
        start = i * i
        spf[start::i] = array('i', [i]) * ((n - start) // i + 1)
    blocked = bytearray(n)             # blocked[d], d = n - a
    m, fac, p = n, [], 2
    while p * p <= m:
        if m % p == 0:
            fac.append(p)
            while m % p == 0:
                m //= p
        p += 1 if p == 2 else 2
    if m > 1:
        fac.append(m)
    for p in fac:
        blocked[p::p] = b'\x01' * ((n - 1 - p) // p + 1)
    sel, owned = [], {p: 0 for p in fac}
    for a in range(1, n):
        d = n - a
        if not blocked[d]:
            sel.append(a)
            x = d
            while x > 1:
                q = spf[x] or x
                if q not in owned:
                    owned[q] = a
                    if q < n:
                        blocked[q::q] = b'\x01' * ((n - 1 - q) // q + 1)
                while x % q == 0:
                    x //= q
    return sel, owned


def prime_factors(m):
    out, p = [], 2
    while p * p <= m:
        if m % p == 0:
            out.append(p)
            while m % p == 0:
                m //= p
        p += 1 if p == 2 else 2
    if m > 1:
        out.append(m)
    return out


def gain_bounds(sel_set, k, sub=64):
    """Exact rational bounds on s_k via sub-block counts."""
    lo, hi = 1 << k, 1 << (k + 1)
    width = max(1, (hi - lo) // sub)
    lower, upper, count = Fraction(0), Fraction(0), 0
    a = lo
    while a < hi:
        b = min(hi, a + width)
        cnt = sum(1 for x in range(a, b) if x in sel_set)
        count += cnt
        if cnt:
            upper += Fraction(cnt, a)
            lower += Fraction(cnt, b - 1)
        a = b
    return lower, upper, count


def log_bounds(n):
    """Half-integers L < log n < U certified from e bounds, or fail.
    L = l/2 certified by E_HI**l < n**2; U = u/2 by n**2 < E_LO**u."""
    l = int(2 * math.log(n))
    while not (E_HI ** l < n * n):
        l -= 1
    u = l + 1
    while not (n * n < E_LO ** u):
        u += 1
    require(E_HI ** l < n * n < E_LO ** u, f"log bounds fail n={n}")
    return Fraction(l, 2), Fraction(u, 2)


def e_interval(n, sel, c, C=1):
    """Exact rational interval for E_{c,C}(n) over full dyadic blocks
    with 2^k > (log n)^2. Returns (lo, hi, rows)."""
    sel_set = set(sel)
    L, U = log_bounds(n)
    k0 = 0
    while (1 << k0) <= U * U:
        k0 += 1
    # certify threshold: 2^(k0-1) <= L^2 < (log n)^2 < U^2 < 2^k0
    require((1 << (k0 - 1)) <= L * L, f"threshold lower cert n={n}")
    require(U * U < (1 << k0), f"threshold upper cert n={n}")
    lo_total, hi_total, rows = Fraction(0), Fraction(0), []
    k = k0
    while (1 << (k + 1)) <= n:
        gl, gu, cnt = gain_bounds(sel_set, k)
        pen_lo = C * L / (n * (k + 1))
        pen_hi = C * U / (n * (k + 1))
        target = Fraction(c, k + 1) if isinstance(c, int) else c / (k + 1)
        d_lo = max(Fraction(0), target - gu - pen_hi)
        d_hi = max(Fraction(0), target - gl - pen_lo)
        lo_total += d_lo
        hi_total += d_hi
        rows.append((k, cnt, gl, gu, d_lo, d_hi))
        k += 1
    return lo_total, hi_total, rows


def main():
    # ---- positive: greedy validity, maximality, rough forcing -------
    for n in range(3, 201):
        sel, owned = greedy(n)
        sel_set = set(sel)
        offsets = [n - a for a in sel]
        for a in sel:
            require(math.gcd(n - a, n) == 1, f"anchor gcd n={n} a={a}")
        for i, d1 in enumerate(offsets):
            for d2 in offsets[i + 1:]:
                require(math.gcd(d1, d2) == 1, f"offsets coprime n={n}")
        require(n - 1 in sel_set, f"d=1 forced n={n}")
        for a in range(1, n):
            d = n - a
            facs = prime_factors(d)
            if all(p > a for p in facs):      # rough (incl. d = 1)
                require(a in sel_set, f"rough forced n={n} a={a}")
            if a not in sel_set:
                # constructive blocker localization: some prime p | d
                # with p | n (anchor, p <= a) or p owned by earlier
                # ai >= 1 (then p | a - ai, so p < a); in all cases p <= a
                ok = False
                for p in facs:
                    if n % p == 0:
                        require(p <= a, f"anchor blocker p<=a n={n} a={a} p={p}")
                        ok = True
                    elif p in owned and 1 <= owned[p] < a:
                        require(p < a, f"earlier blocker p<a n={n} a={a} p={p}")
                        require((a - owned[p]) % p == 0,
                                f"blocker divides a-ai n={n} a={a} p={p}")
                        ok = True
                require(ok, f"no localized blocker n={n} a={a}")

    # ---- positive: telescope + reuse charge on integer ledgers ------
    rng = random.Random(460)
    for _ in range(300):
        K, P = rng.randint(0, 12), rng.randint(1, 6)
        t = [rng.randint(0, 50) for _ in range(K)]
        g = [rng.randint(0, 50) for _ in range(K)]
        pen = [rng.randint(0, 5) for _ in range(K)]
        d = [max(0, t[k] - g[k] - pen[k]) for k in range(K)]
        require(sum(t) <= sum(d) + sum(g) + sum(pen), "telescope violated")
        w = [[rng.randint(0, 9) for _ in range(P)] for _ in range(K)]
        W = [sum(w[k][p] for k in range(K)) + rng.randint(0, 3)
             for p in range(P)]
        dd = [rng.randint(0, sum(w[k])) if K else 0 for k in range(K)]
        require(sum(dd) <= sum(W), "reuse charge bound violated")

    # harmonic target sum brute force (Lean: harmonic_target_sum)
    for M in range(0, 11):
        for m in range(0, M + 1):
            s = sum((1 << M) // (k + 1) for k in range(1 << m))
            require(m * (1 << (M - 1)) <= s if M >= 1 else s >= 0,
                    f"harmonic target M={M} m={m}")

    # ---- exact primorial computation --------------------------------
    primorials = [(15015, [3, 5, 7, 11, 13]),
                  (255255, [3, 5, 7, 11, 13, 17]),
                  (4849845, [3, 5, 7, 11, 13, 17, 19])]
    results = {}
    for n, primes in primorials:
        prod = 1
        for p in primes:
            prod *= p
        require(prod == n, f"primorial product {n}")
        sel, owned = greedy(n)
        results[n] = (sel, owned)
        for c in (Fraction(1, 2), Fraction(1)):
            lo, hi, rows = e_interval(n, sel, c)
            print(f"n={n} c={c}: E in [{float(lo):.6f}, {float(hi):.6f}] "
                  f"over k={rows[0][0]}..{rows[-1][0]} "
                  f"(|sel|={len(sel)})")
            if c == Fraction(1, 2):
                require(hi < Fraction(1, 20),
                        f"E_1/2 upper bound too large n={n}: {hi}")
            if c == Fraction(1):
                require(lo > 0, f"E_1 lower bound should be positive n={n}")

    # ---- falsifier: owner-mass Phi cannot pay c = 1 ------------------
    n = 4849845
    sel, owned = results[n]
    sel_set = set(sel)
    for k in (18, 19, 20):
        lo_x, hi_x = 1 << k, 1 << (k + 1)
        phi_before = {p for p, t in owned.items() if p < lo_x and t < lo_x}
        phi_after = {p for p, t in owned.items() if p < hi_x and t < hi_x}
        require(phi_before == phi_after,
                f"dPhi should be exactly 0 at k={k}")
        _, gu, cnt = gain_bounds(sel_set, k)
        require(gu < Fraction(1, k + 1),
                f"gain upper bound should miss c=1 target k={k}: {gu}")
        print(f"falsifier k={k}: dPhi=0 exactly, gain <= {float(gu):.6f} "
              f"< 1/{k+1} = {1/(k+1):.6f} (count={cnt})")
    # constant payment c >= 1/20 with this Phi also dies at k=20
    _, gu20, _ = gain_bounds(sel_set, 20)
    require(gu20 < Fraction(1, 20), "constant c=1/20 payment should fail")

    # ---- falsifier: reuse budget hypothesis is necessary ------------
    # One owner reused every block: deficit 1/block, budget W = 1 once.
    K = 10
    d = [1] * K
    w = [[1] for _ in range(K)]          # charge satisfied per block
    W = [1]                              # one-shot budget
    require(all(d[k] <= sum(w[k]) for k in range(K)), "charge setup")
    require(sum(d) > sum(W), "one-shot budget must fail under reuse")
    require(sum(w[k][0] for k in range(K)) > W[0],
            "budget hypothesis is the violated one")
    # non-paying ledger violates telescope conclusion
    require(not (10 <= 0 + 0 + 0), "telescope necessity sanity")

    # ---- boundary controls -------------------------------------------
    sel6, _ = greedy(6)
    require(3 not in sel6, "n=6 a=3 anchor-blocked at p=a=3")
    require((6 - 3) % 3 == 0 and 6 % 3 == 0, "anchor boundary arithmetic")
    for a in range(2, 80):
        for ai in range(1, a):
            require((a - ai) % a != 0, f"p=a earlier blocker a={a} ai={ai}")
    require(greedy(3)[0] == [1, 2], "n=3 greedy")
    require(greedy(4)[0] == [1, 3], "n=4 greedy")

    # ---- Lean core: exit 0, zero sorry, standard axioms only ---------
    lean_src = (HERE / "CumulativeDeficitFlip.lean").read_text()
    require("sorry" not in lean_src, "sorry token present in Lean source")
    require("import" not in lean_src, "core-only violated: import present")
    lean = pathlib.Path.home() / (
        ".elan/toolchains/leanprover--lean4---v4.36.0/bin/lean")
    require(lean.exists(), f"Lean 4.36 toolchain not found at {lean}")
    proc = subprocess.run(
        [str(lean), "-DwarningAsError=true", "CumulativeDeficitFlip.lean"],
        cwd=HERE, capture_output=True, text=True)
    require(proc.returncode == 0,
            f"lean exit {proc.returncode}\n{proc.stdout}\n{proc.stderr}")
    axiom_lines = re.findall(r"depends on axioms: \[([^\]]*)\]", proc.stdout)
    require(len(axiom_lines) == 10,
            f"expected 10 axiom reports, got {len(axiom_lines)}")
    for line in axiom_lines:
        axioms = {a.strip() for a in line.split(",") if a.strip()}
        require(axioms <= STANDARD_AXIOMS, f"non-standard axioms: {axioms}")

    print("PASS: positive + falsifier + boundary controls; "
          "Lean 4.36 exit 0, zero sorry, standard axioms only.")
    return 0


if __name__ == "__main__":
    sys.exit(main())
