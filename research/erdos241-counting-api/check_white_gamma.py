#!/usr/bin/env python3
"""White gamma certificate arithmetic checker (exact rationals).

Assembly constant map (GreenGamma.const_M / const_B3, Green 2001):
  c(gamma) = (1+gamma)/2   [mu_2^2 lower bound fed to GreenWhiteInput]
  cube(gamma) = 4/(1+gamma) = 2/c(gamma)
White 2024 (published, not ours): c = 0.574636066.
Hence gamma >= 2*0.574636066 - 1 = 0.149272132 is exactly the
threshold: larger gamma -> larger c -> smaller cube bound.
Green's gamma > 1/7 = 0.142857... is below it (c = 4/7 < White).
"""
from fractions import Fraction as F

WHITE_C = F(574636066, 10**9)
GAMMA0 = F(149272132, 10**9)


def c_of(g): return (1 + g) / 2
def cube_of(g): return F(4) / (1 + g)


def check(cond, msg):
    if not cond:
        raise SystemExit(f"FAIL: {msg}")


# positive controls
check(c_of(GAMMA0) == WHITE_C, "boundary: c(gamma0) == White c exactly")
check(cube_of(GAMMA0) == 2 / WHITE_C, "cube(gamma0) == 2/White_c")
check(c_of(F(1, 7)) == F(4, 7), "Green: c(1/7) == 4/7")
check(cube_of(F(1, 7)) == F(7, 2), "Green: cube(1/7) == 7/2")
for g in [GAMMA0, F(15, 100), F(1, 6), F(1, 5)]:
    check(c_of(g) >= WHITE_C, f"gamma={g} reaches White c")
    check(cube_of(g) <= 2 / WHITE_C, f"gamma={g} cube <= White cube")
# monotonicity direction (the load-bearing sign)
gs = [F(1, 7), F(145, 1000), GAMMA0, F(16, 100)]
check(all(c_of(a) < c_of(b) for a, b in zip(gs, gs[1:])), "c increasing in gamma")
check(all(cube_of(a) > cube_of(b) for a, b in zip(gs, gs[1:])), "cube decreasing in gamma")
# falsifiers: below threshold must NOT reach White
for g in [F(1, 7), F(149272131, 10**9), F(149, 1000), F(0)]:
    check(c_of(g) < WHITE_C, f"falsifier gamma={g} below White c")
    check(cube_of(g) > 2 / WHITE_C, f"falsifier gamma={g} cube above White")
check(GAMMA0 > F(1, 7), "White threshold strictly above Green 1/7")
# boundary: gamma -> -1 blows up / nonpositive c excluded by 0<gamma hyp
check(c_of(F(0)) == F(1, 2), "boundary gamma=0 gives c=1/2 (cube 4)")
print("PASS check_white_gamma: gamma>=0.149272132 <=> c=(1+gamma)/2>=0.574636066, "
      "cube=4/(1+gamma)<=2/0.574636066; Green 1/7 falsifier below threshold")
