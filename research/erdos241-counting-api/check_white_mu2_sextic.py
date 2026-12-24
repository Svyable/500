#!/usr/bin/env python3
"""Controls for WhiteMu2Sextic.lean (Erdos 241, White mu2 sextic upper).

f(x)=3947/6720+(19/2)x^2-138x^4+603x^6 on [-1/2,1/2], mass 1,
E(f)=int (f*f)^2 = 231417857351469731/398239733219328000
~= 0.5811018792, improving quartic 3821180009/6518191680
~= 0.5862331451 (#437), above White's published bracket
[0.574636066, 0.574642912] (White 2024, not ours).
Exact Fractions, two independent routes; explicit raises; python3 -O.
"""
from fractions import Fraction
from math import comb

def check(cond, msg):
    if not cond:
        raise SystemExit(f"CONTROL FAILURE: {msg}")

C = [Fraction(3947, 6720), Fraction(19, 2), Fraction(-138), Fraction(603)]
E_EXACT = Fraction(231417857351469731, 398239733219328000)
QUARTIC_E = Fraction(3821180009, 6518191680)

# mass exactly 1; boundary values
mass = sum(C[k] * 2 * Fraction(1, 2) ** (2 * k + 1) / (2 * k + 1)
           for k in range(4))
check(mass == 1, "mass = 1")
f_half = sum(C[k] * Fraction(1, 4) ** k for k in range(4))
check(f_half == Fraction(12631, 3360), f"f(1/2) exact, got {f_half}")
check(C[0] > Fraction(1, 2), "f(0) > 1/2")

# positivity SOS: f = 603 x^2 (x^2-3/20)^2 + (429/10)(x^2-1627/34320)^2
#                    + 94354297/192192000  (in u=x^2)
gamma = Fraction(94354297, 192192000)
check(gamma > 0, "SOS constant positive")
# expand SOS in u and compare coefficients u^3,u^2,u^1,u^0
sos = [gamma + Fraction(429, 10) * Fraction(1627, 34320) ** 2,
       603 * Fraction(9, 400) - 2 * Fraction(429, 10) * Fraction(1627, 34320),
       -2 * 603 * Fraction(3, 20) + Fraction(429, 10),
       Fraction(603)]
check(sos == [C[0], C[1], C[2], C[3]], "SOS expansion matches f")
# bounded by 13 on support: crude exact bound c0+19/8+603/64 < 13
check(C[0] + Fraction(19, 8) + Fraction(603, 64) < 13, "bound 13")

# Route 1: coeffA expansion f(y)f(t-y), integrate y in [t-1/2,1/2]
coeffA = []
for i in range(13):
    d = {}
    for k in range(4):
        for l in range(4):
            m = i - 2 * k
            if 0 <= m <= 2 * l:
                coef = C[k] * C[l] * comb(2 * l, m) * (-1) ** m
                d[2 * l - m] = d.get(2 * l - m, Fraction(0)) + coef
    coeffA.append(d)
g1 = {}
for i, d in enumerate(coeffA):
    for p, coef in d.items():
        g1[p] = g1.get(p, Fraction(0)) + coef * Fraction(1, 2) ** (i + 1) / (i + 1)
        for q in range(i + 2):
            g1[p + q] = (g1.get(p + q, Fraction(0))
                         - coef / (i + 1) * comb(i + 1, q)
                         * Fraction(-1, 2) ** (i + 1 - q))
g1 = {p: v for p, v in g1.items() if v}
E1 = 2 * sum(a * b / Fraction(p + q + 1)
             for p, a in g1.items() for q, b in g1.items())
check(E1 == E_EXACT, f"route1 E exact, got {E1}")

# Route 2: two-variable polynomial dict, integrate y-monomials directly
poly = {}
for k in range(4):
    for l in range(4):
        for m in range(2 * l + 1):
            coef = C[k] * C[l] * comb(2 * l, m) * (-1) ** m
            key = (2 * l - m, 2 * k + m)
            poly[key] = poly.get(key, Fraction(0)) + coef
g2 = {}
for (p, m), coef in poly.items():
    g2[p] = g2.get(p, Fraction(0)) + coef * Fraction(1, 2) ** (m + 1) / (m + 1)
    for q in range(m + 2):
        g2[p + q] = (g2.get(p + q, Fraction(0))
                     - coef / (m + 1) * comb(m + 1, q)
                     * Fraction(-1, 2) ** (m + 1 - q))
g2 = {p: v for p, v in g2.items() if v}
check(g1 == g2, "routes agree on gPoly")
E2 = 2 * sum(a * b / Fraction(p + q + 1)
             for p, a in g2.items() for q, b in g2.items())
check(E2 == E_EXACT, "route2 E exact")

# gPoly boundary/structure: g(1)=0, g(0)=2255060347/1614412800,
# mass of autoconvolution = 1 (int_0^1 g = 1/2), absent powers 8,10,12
check(sum(g1.values()) == 0, "g(1) = 0")
check(g1[0] == Fraction(2255060347, 1614412800), "g(0) exact")
check(sum(v / Fraction(p + 1) for p, v in g1.items()) == Fraction(1, 2),
      "int_0^1 g = 1/2 (autoconv mass 1)")
check(all(p not in g1 for p in (8, 10, 12)), "g powers 8,10,12 absent")
check(max(g1) == 13, "g degree 13")

# direction / falsifiers
check(Fraction(1, 2) < Fraction(4, 7) < Fraction(574636066, 10**9)
      < Fraction(574642912, 10**9) < E_EXACT < QUARTIC_E
      < Fraction(3, 5) < Fraction(2, 3), "direction chain")
check(not E_EXACT <= Fraction(581, 1000), "falsifier: E <= 0.581 false")
check(not E_EXACT <= Fraction(574642912, 10**9),
      "falsifier: E <= White upper false (no undershoot)")
check(not E_EXACT >= QUARTIC_E, "falsifier: sextic beats quartic")
check(E_EXACT - Fraction(574642912, 10**9) < Fraction(65, 10000),
      "upper gap < 0.0065")
# rounded coefficients are near-optimal: perturbing c6 by +-10 worsens E
def energy_of(c):
    gg = {}
    pp = {}
    for k in range(4):
        for l in range(4):
            for m in range(2 * l + 1):
                coef = c[k] * c[l] * comb(2 * l, m) * (-1) ** m
                key = (2 * l - m, 2 * k + m)
                pp[key] = pp.get(key, Fraction(0)) + coef
    for (p, m), coef in pp.items():
        gg[p] = gg.get(p, Fraction(0)) + coef * Fraction(1, 2) ** (m + 1) / (m + 1)
        for q in range(m + 2):
            gg[p + q] = (gg.get(p + q, Fraction(0))
                         - coef / (m + 1) * comb(m + 1, q)
                         * Fraction(-1, 2) ** (m + 1 - q))
    return 2 * sum(a * b / Fraction(p + q + 1)
                   for p, a in gg.items() for q, b in gg.items() if a and b)
for delta in (10, -10):
    c_pert = C.copy()
    c_pert[3] += delta
    c_pert[0] -= Fraction(delta, 448)  # keep mass 1
    check(energy_of(c_pert) > E_EXACT, f"c6 perturbation {delta} worsens")

print(f"white mu2 sextic controls PASS (E={float(E_EXACT):.10f})")
