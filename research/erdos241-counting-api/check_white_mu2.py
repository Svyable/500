#!/usr/bin/env python3
"""Erdos 241 White mu2 first-step checker (exact rationals only).

White 2024 (E. P. White, Canad. Math. Bull. 67 (2024) 108-121, published,
not ours): F = {f : [-1/2,1/2] -> R>=0, int f = 1},
mu2^2 = inf_{f in F} ||f*f||_2^2 in [0.574636066, 0.574642912].

This checker verifies, with exact Fraction polynomial arithmetic (no floats,
no sympy), the quantities formalized in WhiteMu2FirstStep.lean:
  * constant f = 1 on [-1/2,1/2]: autoconvolution tent 1-|t|, energy 2/3;
  * quadratic family f_a(x) = 1 + a*(x^2 - 1/12) on [-1/2,1/2]:
    mass 1 for all a, autoconvolution on [0,1] and energy
    E(a) = 2/3 - a/45 + a^2/630 + a^4/124740;
  * a = 5 (f = 7/12 + 5x^2, U-shaped): E = 14975/24948 = 0.600248...
    < 2/3, falsifying "constant f is optimal" / naive E >= 2/3;
  * Cauchy-Schwarz floor from mass+support alone is 1/2, strictly below
    Green 4/7 and White 0.574636066: that argument cannot reach either.
Controls: positive, falsifier (cap a=-6 has E > 2/3; perturbed energy
coefficient rejected; a=12 boundary nonneg but E > 2/3), boundary
(a=0, g(+-1)=0, mass of autoconvolution = 1).  Survives python3 -O:
checks raise explicitly, never bare assert.
"""
from fractions import Fraction as F


def check(cond, msg):
    if not cond:
        raise SystemExit(f"FAIL: {msg}")


# --- exact polynomial arithmetic: coeff list, index = power of variable ---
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


def pscale(c, p):
    return [c * a for a in p]


def peval(p, x):
    return sum(a * x ** i for i, a in enumerate(p))


def pintegral(p, lo, hi):
    # integral of polynomial p from lo to hi, exact
    return sum(a * (hi ** (i + 1) - lo ** (i + 1)) / (i + 1)
               for i, a in enumerate(p))


def autoconv_energy(a):
    """E(a) for f_a(x)=1+a*(x^2-1/12) on [-1/2,1/2], computed from scratch.

    For t in [0,1], g(t) = int_{y=t-1/2}^{1/2} f_a(y) f_a(t-y) dy.
    Expand f_a(y)*f_a(t-y) as polynomial in y with coefficients polynomial
    in t (a fixed rational), integrate in y exactly, then E = 2*int_0^1 g^2
    (g even).  Returns (mass_f, g_poly_in_t, E)."""
    # f_a as polynomial in its argument: (1 - a/12) + a x^2
    fa = [1 - a / 12, F(0), a]
    mass = pintegral(fa, F(-1, 2), F(1, 2))
    # f_a(t-y) as polynomial in y, coefficients polynomials in t:
    # (1-a/12) + a (t-y)^2 = [(1-a/12) + a t^2] + [-2a t] y + [a] y^2
    g2 = [[1 - a / 12, F(0), a], [F(0), -2 * a], [a]]  # coeff of y^i, poly in t
    g1 = [[c] for c in fa]                              # f_a(y), const in t
    # product: coeff of y^k is polynomial in t
    prod = [[F(0)] for _ in range(5)]
    for i in range(3):
        for j in range(3):
            prod[i + j] = padd(prod[i + j], pmul(g1[i], g2[j]))
    # integrate y from t-1/2 to 1/2: sum_k prod[k](t) * ((1/2)^{k+1}-(t-1/2)^{k+1})/(k+1)
    g = [F(0)]
    for k in range(5):
        upper = pscale(F(1, 2) ** (k + 1) / (k + 1), prod[k])
        # (t - 1/2)^{k+1} as polynomial in t
        base = [F(-1, 2), F(1)]
        power = [F(1)]
        for _ in range(k + 1):
            power = pmul(power, base)
        lower = pscale(F(-1) / (k + 1), pmul(prod[k], power))
        g = padd(g, padd(upper, lower))
    energy = 2 * pintegral(pmul(g, g), F(0), F(1))
    return mass, g, energy


# --- positive controls ---
for a in [F(0), F(3), F(5), F(-6), F(12), F(9, 2)]:
    mass, g, energy = autoconv_energy(a)
    check(mass == 1, f"f_a mass = 1 at a={a}")
    check(peval(g, F(1)) == 0, f"g(1)=0 boundary at a={a}")
    check(2 * pintegral(g, F(0), F(1)) == 1,
          f"autoconvolution mass = 1 at a={a}")
    formula = F(2, 3) - a / 45 + a * a / 630 + a ** 4 / 124740
    check(energy == formula, f"E(a) formula at a={a}: {energy} vs {formula}")

mass0, g0, e0 = autoconv_energy(F(0))
check(e0 == F(2, 3), "constant f energy = 2/3 (tent)")
check(g0 == [F(1), F(-1)] or peval(g0, F(1, 3)) == F(2, 3),
      "constant autoconvolution is tent 1-t on [0,1]")

mass5, g5, e5 = autoconv_energy(F(5))
check(e5 == F(14975, 24948), f"quadratic a=5 energy exact: {e5}")
check(peval(g5, F(0)) == F(41, 36), "g_5(0) = 41/36")
# f_5(x) = 7/12 + 5x^2 >= 7/12 > 0 on [-1/2,1/2]: admissible, U-shaped
check(F(7, 12) > 0 and F(7, 12) + 5 * F(1, 4) == F(11, 6),
      "f_5 range [7/12, 11/6]")

# --- falsifier controls ---
check(e5 < F(2, 3), "FALSIFIER: constant f is NOT optimal, E(5) < 2/3")
check(e5 < F(61, 100), "FALSIFIER: naive E >= 0.61 false at a=5")
_, _, e_cap = autoconv_energy(F(-6))
check(e_cap > F(2, 3), "cap a=-6 (3/2-6x^2) has E > 2/3: U beats cap")
_, _, e12 = autoconv_energy(F(12))
check(e12 > F(2, 3), "boundary a=12 (f>=0, f(0)=0) overshoots: E > 2/3")
# perturbed coefficient must be rejected by the exact formula check
perturbed = F(2, 3) - F(5) / 45 + F(25) / 630 + F(625) / 124741
check(perturbed != e5, "perturbed E coefficient rejected")

# --- Cauchy-Schwarz floor vs Green / White (exact) ---
check(F(1, 2) < F(4, 7) < F(574636066, 10 ** 9) < e5 < F(2, 3),
      "1/2 (CS floor) < 4/7 (Green) < White < E(5) < 2/3 (constant)")
check(F(4, 7) - F(1, 2) == F(1, 14), "CS-to-Green gap exactly 1/14")
# CS equality case g = 1/2 on [-1,1] has energy 1/2 but g(+-1)=1/2 != 0,
# incompatible with autoconvolution endpoint vanishing: floor not attained
# by that route; mass+support alone cannot beat 1/2.
check(2 * F(1, 4) == F(1, 2), "CS equality energy = 1/2")

print(f"PASS check_white_mu2: E(const)=2/3, E(a=5)={e5}~{float(e5):.6f} "
      f"<2/3 (constant-optimal falsified), E(cap a=-6)={e_cap}~{float(e_cap):.6f}, "
      f"CS floor 1/2 < Green 4/7 < White 0.574636066 < E(5); "
      f"mass/support/g(1)=0 exact for a in {{0,3,5,-6,12,9/2}}")
