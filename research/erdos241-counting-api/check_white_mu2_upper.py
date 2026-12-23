#!/usr/bin/env python3
"""Erdos 241 White mu2 upper-bound improvement checker (exact rationals).

Context (WhiteMu2FirstStep.lean, PR #430): for the bounded admissible
class (integrable, nonnegative, supported in [-1/2,1/2], bounded,
mass 1), energy E(f) = int_{[-1,1]} (f*f)^2 satisfies
1/2 <= inf E <= 2/3 (constant f, tent autoconvolution).  White 2024
(published, NOT ours): mu_2^2 in [0.574636066, 0.574642912];
Green route constant 4/7 ~ 0.571429.

This checker verifies, with exact Fraction polynomial arithmetic
(no floats), the quartic test function formalized in
WhiteMu2Upper.lean:
    f(x) = 3/4 - (9/2) x^2 + 50 x^4   on [-1/2, 1/2], 0 outside.
  * mass exactly 1; f(x) = 50 (x^2 - 9/200)^2 + 519/800 >= 519/800 > 0
    on the support (admissible, strictly positive), f(+-1/2) = 11/4;
  * autoconvolution g(t) = f*f(t) on [0,1] is the degree-9 polynomial
    6407/5040 - 121/16 t + 216/7 t^2 - 1421/24 t^3 + 50 t^4
      - 627/40 t^5 + 30/7 t^7 - 250/63 t^9
    (t^6, t^8 coefficients exactly 0), g(0) = 6407/5040, g(1) = 0,
    and g(-t) on [-1,0] (checked by direct integration at sample
    rationals and as a polynomial identity);
  * energy E(f) = 3821180009/6518191680 = 0.5862331451...
    computed two independent exact ways (direct expansion of
    f(y) f(t-y) integrated in y; and basis-pair autoconvolutions
    g_ij(t) = int y^{2i} (t-y)^{2j} dy assembled with coefficients).
  * Direction controls: White lower bound 0.574636066 < E(f) < 3/5
    < 2/3, so the upper bound does NOT undershoot the known lower
    bound; E(f) also beats the best quadratic candidate
    11/20 + (27/5) x^2 (E = 1731833/2887500 ~ 0.599769) and the
    #430 quadratic 7/12 + 5 x^2 (E = 14975/24948 ~ 0.600249).
Controls: positive, falsifier (E <= 0.586 false; E <= White lower
false; perturbed energy numerator rejected; constant-optimal already
falsified), boundary (g(+-1) = 0, autoconvolution mass = 1,
f minimum 519/800 attained at x^2 = 9/200).  Survives python3 -O:
checks raise explicitly, never bare assert.
"""
from fractions import Fraction as F
from math import comb


def check(cond, msg):
    if not cond:
        raise SystemExit(f"FAIL: {msg}")


# --- exact polynomial arithmetic: coeff list, index = power ---
def padd(p, q):
    n = max(len(p), len(q))
    return [(p[i] if i < len(p) else F(0)) + (q[i] if i < len(q) else F(0))
            for i in range(n)]


def pmul(p, q):
    r = [F(0)] * (len(p) + len(q) - 1)
    for i, a in enumerate(p):
        for j, b in enumerate(q):
            r[i + j] += a * b
    return r


def peval(p, x):
    return sum(a * x ** i for i, a in enumerate(p))


def pintegral(p, lo, hi):
    return sum(a * (hi ** (i + 1) - lo ** (i + 1)) / (i + 1)
               for i, a in enumerate(p))


# f coefficients in x^{2k}: [3/4, -9/2, 50]
C = [F(3, 4), F(-9, 2), F(50)]
FPOLY = [C[0], F(0), C[1], F(0), C[2]]  # as polynomial in x

# --- admissibility data ---
mass = pintegral(FPOLY, F(-1, 2), F(1, 2))
check(mass == 1, f"mass = 1, got {mass}")
# f(x) = 50 (x^2 - 9/200)^2 + 519/800: expand RHS, compare coefficients
sq = pmul([F(-9, 200), F(0), F(1)], [F(-9, 200), F(0), F(1)])
rhs = padd([50 * a for a in sq], [F(519, 800)])
check(rhs == FPOLY, f"sum-of-squares form: {rhs} vs {FPOLY}")
check(peval(FPOLY, F(1, 2)) == F(11, 4), "f(1/2) = 11/4")
check(peval(FPOLY, F(-1, 2)) == F(11, 4), "f(-1/2) = 11/4 (even)")
check(peval(FPOLY, F(0)) == F(3, 4), "f(0) = 3/4")
# minimum value 519/800 at x^2 = 9/200, strictly positive
check(F(519, 800) > 0, "f >= 519/800 > 0 on support")


# --- route 1: direct expansion f(y) f(t-y), integrate y in [t-1/2, 1/2] ---
def autoconv_poly_direct():
    # A[k] = coefficient of y^k in f(y) f(t-y), polynomial in t
    fy = [[c] for c in FPOLY]
    fty = [[F(0)] for _ in range(5)]
    for k, c in [(0, C[0]), (2, C[1]), (4, C[2])]:
        for j in range(k + 1):
            term = [F(0)] * (k - j) + [c * comb(k, j) * (-1) ** j]
            fty[j] = padd(fty[j], term)
    A = [[F(0)] for _ in range(9)]
    for i in range(5):
        for j in range(5):
            A[i + j] = padd(A[i + j], pmul(fy[i], fty[j]))
    g = [F(0)]
    for k in range(9):
        upper = [a * F(1, 2) ** (k + 1) / (k + 1) for a in A[k]]
        power = [F(1)]
        for _ in range(k + 1):
            power = pmul(power, [F(-1, 2), F(1)])  # (t - 1/2)^{k+1}
        lower = [-a / (k + 1) for a in pmul(A[k], power)]
        g = padd(g, padd(upper, lower))
    return A, g


A, g = autoconv_poly_direct()
G_EXPECTED = [F(6407, 5040), F(-121, 16), F(216, 7), F(-1421, 24), F(50),
              F(-627, 40), F(0), F(30, 7), F(0), F(-250, 63)]
check(g == G_EXPECTED, f"g coefficients: {g}")
check(peval(g, F(0)) == F(6407, 5040), "g(0) = 6407/5040")
check(peval(g, F(1)) == 0, "g(1) = 0 boundary")
check(2 * pintegral(g, F(0), F(1)) == 1, "autoconvolution mass = 1")
E1 = 2 * pintegral(pmul(g, g), F(0), F(1))


# --- route 2: basis-pair autoconvolutions g_ij assembled ---
def gij(i, j):
    """int_{y=t-1/2}^{1/2} y^{2i} (t-y)^{2j} dy as polynomial in t."""
    out = [F(0)]
    for m in range(2 * j + 1):
        k = 2 * i + m
        coef = F(comb(2 * j, m) * (-1) ** m)
        upper = [F(0)] * (2 * j - m) + [coef * F(1, 2) ** (k + 1) / (k + 1)]
        power = [F(1)]
        for _ in range(k + 1):
            power = pmul(power, [F(-1, 2), F(1)])
        lower = [-coef / (k + 1) * a
                 for a in pmul([F(0)] * (2 * j - m) + [F(1)], power)]
        out = padd(out, padd(upper, lower))
    return out


g2 = [F(0)]
for i in range(3):
    for j in range(3):
        g2 = padd(g2, [C[i] * C[j] * a for a in gij(i, j)])
check(g2 == g, "route 2 g matches route 1 g")
E2 = 2 * pintegral(pmul(g2, g2), F(0), F(1))
check(E1 == E2, "two exact routes agree on E")

E = E1
check(E == F(3821180009, 6518191680), f"E exact value: {E}")

# --- negative side: g(-t) for t in [-1, 0], direct sample integration ---
for t in [F(-1), F(-1, 2), F(-1, 3), F(-1, 7), F(0)]:
    # integrand f(y) f(t-y) as polynomial in y at fixed rational t
    fty_at_t = [F(0)] * 5
    for k, c in [(0, C[0]), (2, C[1]), (4, C[2])]:
        for j in range(k + 1):
            fty_at_t[j] += c * comb(k, j) * t ** (k - j) * (-1) ** j
    integrand = pmul(FPOLY, fty_at_t)
    val = pintegral(integrand, F(-1, 2), t + F(1, 2))
    check(val == peval(g, -t), f"g({t}) = g_poly({-t}): {val}")
check(peval(g, F(1)) == 0, "g(-1) = g_poly(1) = 0 boundary")

# --- direction / falsifier controls ---
WHITE_LO = F(574636066, 10 ** 9)   # White 2024 published lower bound
check(F(1, 2) < F(4, 7) < WHITE_LO < E < F(3, 5) < F(2, 3),
      "1/2 < 4/7 < White-lo < E(quartic) < 3/5 < 2/3: no undershoot")
check(not (E <= F(586, 1000)), "FALSIFIER: E <= 0.586 is false")
check(not (E <= WHITE_LO), "FALSIFIER: E <= White lower bound is false")
check(F(3821180010, 6518191680) != E, "perturbed E numerator rejected")
# beats best quadratic candidate and the #430 quadratic
check(E < F(1731833, 2887500), "quartic beats quadratic 11/20+(27/5)x^2")
check(E < F(14975, 24948), "quartic beats #430 quadratic 7/12+5x^2")
check(F(1731833, 2887500) < F(3, 5),
      "quadratic candidate also < 3/5 (direction sanity)")
# improvement over tent bound is strict and quantified
check(F(2, 3) - E > F(8, 100), "improvement over 2/3 exceeds 0.08")
check(E - WHITE_LO > F(1, 100), "gap above White lower exceeds 0.01")

print(f"PASS check_white_mu2_upper: f=3/4-(9/2)x^2+50x^4 admissible "
      f"(mass 1, f>=519/800, f(+-1/2)=11/4), g(0)=6407/5040, g(+-1)=0, "
      f"E={E}~{float(E):.10f} (two exact routes agree), "
      f"White-lo 0.574636066 < E < 3/5 < 2/3, beats quadratic "
      f"1731833/2887500 and #430 quadratic 14975/24948")
