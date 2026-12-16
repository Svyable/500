#!/usr/bin/env python3
"""Exact replay for the Atlas 426 pd-common-complement falsifier.

Positive controls: the two 30-point tiles in Z4 x Z9 x Z25 tile with each
other, share the tabulated rational pd complement, and the Fourier table
(by primary order) is nonnegative.
Negative controls: the first-coordinate character certificate excludes a
common actual complement; perturbing one table entry breaks convolution.
Boundary control: the period-42 triple from #149 shares a pd complement
and an actual common complement of least period 6, but no common
complement of least period 42.  Period 42 is a test, not a proof.
"""
import itertools
from fractions import Fraction


def check(cond, msg):
    if not cond:
        raise SystemExit(f"FAIL: {msg}")


# --- The Z900 falsifier -------------------------------------------------
def pval(x, p):
    x %= p * p
    return 2 if x == 0 else (1 if x % p == 0 else 0)


W = {
    (0, 0, 0): 10, (0, 1, 0): 8, (0, 1, 1): 12, (0, 1, 2): 12,
    (0, 2, 0): 8, (1, 0, 0): 10, (1, 1, 1): 45, (1, 2, 1): 60,
    (2, 0, 0): 10, (2, 1, 1): 45, (2, 2, 2): 240,
}


def g(x, table=W):
    v = (pval(x[0], 2), pval(x[1], 3), pval(x[2], 5))
    return Fraction(table.get(v, 0), 240)


F0 = [(a, b, c) for a in (0, 2) for b in (0, 3, 6) for c in range(5)]
F1 = [(a, b, c) for a in (0, 1) for b in range(3) for c in (0, 5, 10, 15, 20)]
G = list(itertools.product(range(4), range(9), range(25)))


def sub(x, a):
    return ((x[0] - a[0]) % 4, (x[1] - a[1]) % 9, (x[2] - a[2]) % 25)


def add(x, a):
    return ((x[0] + a[0]) % 4, (x[1] + a[1]) % 9, (x[2] + a[2]) % 25)


check(len(F0) == len(F1) == 30 and len(G) == 900, "sizes")
check(g((0, 0, 0)) == 1 and all(g(x) >= 0 for x in G), "g normalization")
check(sum(g(x) for x in G) == 30, "g mass")
for F in (F0, F1):
    check(all(sum(g(sub(x, a)) for a in F) == 1 for x in G), "convolution")
for F, D in ((F0, F1), (F1, F0)):
    check(len({add(a, d) for a in F for d in D}) == 900, "individual tiling")

# Fourier coefficients by primary order tuple s = (s2, s3, s5).
# Class masses m_v and character averages r_p(v, s) are exact rationals:
# r = 1 if s = 0 or v > s-1, -1/(p-1) if v = s-1, else 0.
def class_size(v):
    n = 1
    for vi, p in zip(v, (2, 3, 5)):
        n *= 1 if vi == 2 else (p - 1) * p ** (1 - vi)
    return n


def avg(v, s, p):
    if s == 0 or v > s - 1:
        return Fraction(1)
    if v == s - 1:
        return Fraction(-1, p - 1)
    return Fraction(0)


fourier = {}
for s in itertools.product(range(3), repeat=3):
    total = Fraction(0)
    for v in itertools.product(range(3), repeat=3):
        mass = Fraction(W.get(v, 0), 240) * class_size(v)
        prod = Fraction(1)
        for vi, si, p in zip(v, s, (2, 3, 5)):
            prod *= avg(vi, si, p)
        total += mass * prod
    fourier[s] = total
    check(total >= 0, f"Fourier coefficient at order {s}")
check(fourier[(0, 0, 0)] == 30, "trivial Fourier coefficient")
check(sorted(set(fourier.values())) ==
      [Fraction(0), Fraction(1), Fraction(9, 8), Fraction(5, 4),
       Fraction(5), Fraction(15, 2), Fraction(30)], "Fourier value set")

# No-common-complement certificate: a common complement D would have
# |D| = 30 and first-coordinate counts n0=n1=n2=n3 (forced by the order-2
# character vanishing on D via F0 and the order-4 character via F1),
# hence 4 | 30, impossible.  Verify the two character sums on the tiles.
check(sum((-1) ** a[0] for a in F0) == 30, "order-2 sum on F0")
check(sum(1j ** a[0] for a in F1) == 15 * (1 + 1j), "order-4 sum on F1")
check(30 % 4 != 0, "cardinality obstruction")

# Negative control: one perturbed table entry breaks convolution.
bad = dict(W)
bad[(0, 0, 0)] += 1
check(any(sum(g(sub(x, a), bad) for a in F0) != 1 for x in G),
      "perturbed table must fail")

# --- Period-42 boundary test (test only, not proof) ---------------------
A = [0, 7, 14, 21, 28, 35]
B2 = [6, 7, 20, 21, 34, 35]
B3 = [6, 7, 14, 27, 28, 35]
tiles42 = [A, B2, B3]


def tiles42_with(F, D):
    return len({(a + d) % 42 for a in F for d in D}) == 42


def least_period42(D):
    s = set(D)
    return all({(d + t) % 42 for d in s} != s
               for t in (1, 2, 3, 6, 7, 14, 21))


# Common pd complement g42(x) = 1_{6 | x}; Fourier transform is 7 at
# multiples of 7 and 0 elsewhere, hence nonnegative.
for F in tiles42:
    check(all(sum(1 for a in F if (x - a) % 6 == 0) == 1 for x in range(42)),
          "period-42 pd convolution")
common6 = [0, 6, 12, 18, 24, 30, 36]
check(all(tiles42_with(F, common6) for F in tiles42),
      "period-42 actual common complement")

# Every complement of the anchor A chooses one point from each residue
# class modulo 7: 6^7 transversals.
counts = {"A+B2 least42": 0, "A+B3 least42": 0,
          "triple least42": 0, "triple common": 0}
for choices in itertools.product(range(6), repeat=7):
    D = [r + 7 * choices[r] for r in range(7)]
    if not tiles42_with(A, D):
        raise SystemExit("FAIL: transversal must complement anchor")
    ok2, ok3 = tiles42_with(B2, D), tiles42_with(B3, D)
    if ok2 and ok3:
        counts["triple common"] += 1
    if least_period42(D):
        if ok2:
            counts["A+B2 least42"] += 1
        if ok3:
            counts["A+B3 least42"] += 1
        if ok2 and ok3:
            counts["triple least42"] += 1
check(counts == {"A+B2 least42": 4368, "A+B3 least42": 378,
                 "triple least42": 0, "triple common": 6},
      f"period-42 counts {counts}")

print("PD_COMMON_REPLAY_PASS")
print("fourier values:", sorted(set(fourier.values())))
print("period42 counts:", counts)
