#!/usr/bin/env python3
"""Erdos 241 White-ledger certificate checker (exact rationals + numeric).

Green's test function p gives gamma(p) = 2/S^3, S = sum_{r>=1} |amp r|^(4/3)
(GreenGamma.lean).  The landed S_le bound is
  S <= 2407577/10^6 + (105/100)*(3/5)/273,
which certifies gamma(p) >= 1429/10000 = 0.1429 > 1/7 exactly -- the 1/7 in
Theorem 12 is a weakening, not the value of the certificate.  Feeding
gamma = 1429/10000 through WhiteGammaAssembly.gammaAssembly gives
GreenWhiteInput c with c = (1+gamma)/2 = 11429/20000 > 4/7, cube constant
4/(1+gamma) = 40000/11429 < 7/2.  This does NOT reach White's
c = 0.574636066 (needs gamma >= 0.149272132); the gap is exact below.
Numeric section (mpmath, computational only, not Lean): gamma(p) itself is
~0.142963 < 0.149272132, so Green's p cannot supply White's certificate;
a different smoothing certificate (White 2024) is the exact wall.
"""
from fractions import Fraction as F

S_BOUND = F(2407577, 10**6) + F(105, 100) * F(3, 5) / 273
GAMMA0 = F(1429, 10000)
WHITE_GAMMA = F(149272132, 10**9)
WHITE_C = F(574636066, 10**9)


def check(cond, msg):
    if not cond:
        raise SystemExit(f"FAIL: {msg}")


# positive controls: exact certificate gamma(p) >= 1429/10000 > 1/7
check(S_BOUND**3 * GAMMA0 <= 2, "S_bound^3 * 1429/10000 <= 2 (gamma >= GAMMA0)")
check(GAMMA0 > F(1, 7), "1429/10000 > 1/7 strict improvement")
c0 = (1 + GAMMA0) / 2
check(c0 == F(11429, 20000), "c = 11429/20000")
check(c0 > F(4, 7), "c beats Green 4/7")
check(F(4) / (1 + GAMMA0) == F(40000, 11429), "cube = 40000/11429")
check(F(40000, 11429) < F(7, 2), "cube beats 7/2")
# falsifiers: certificate does not reach White; next decimal step uncertified
check(GAMMA0 < WHITE_GAMMA, "1429/10000 below White gamma threshold")
check(c0 < WHITE_C, "11429/20000 below White c")
check(WHITE_GAMMA - GAMMA0 == F(6372132, 10**9), "exact gamma gap 0.006372132")
check(S_BOUND**3 * F(143, 1000) > 2, "143/1000 NOT certified by landed S_le")
check(S_BOUND**3 * F(14291, 100000) > 2, "14291/100000 NOT certified by S_le")
# boundary controls
check((1 + F(1, 7)) / 2 == F(4, 7), "boundary gamma=1/7 gives c=4/7")
check((1 + WHITE_GAMMA) / 2 == WHITE_C, "boundary gamma=threshold gives White c")
# error-factor sign: naive ledger monotonicity fails when (1-2048*err) < 0,
# so the Lean proof's case split (small error / LHS <= 0) is load-bearing
check(F(1, 7) * -1 > F(1429, 10000) * -1, "negative factor reverses gamma order")
check(F(1, 7) * 1 < F(1429, 10000) * 1, "positive factor preserves gamma order")

# numeric cross-check (computational, mpmath): gamma(p) from amp series,
# abs_amp_even/odd formulas (GreenGamma.lean, Green eq. (26))
try:
    from mpmath import mp, mpf, pi
except ImportError:
    print("PASS check_white_ledger: gamma>=1429/10000>1/7 exact, c=11429/20000>4/7, "
          "cube=40000/11429<7/2; White gap gamma 0.006372132 exact; "
          "mpmath unavailable: numeric cross-check skipped")
    raise SystemExit(0)
mp.dps = 50
S = mpf(0)
for r in range(1, 4001):
    if r % 2 == 1:
        a = 240 / (pi**3 * r**3) - 1920 / (pi**5 * r**5)
    else:
        a = 40 / (pi**2 * r**2) - 960 / (pi**4 * r**4)
    S += abs(a) ** (mpf(4) / 3)
gamma_num = 2 / S**3
check(mpf("0.1429") < gamma_num < mpf("0.1430"), f"gamma(p) numeric {gamma_num}")
check(gamma_num < mpf("0.149272132"), "Green p below White threshold (numeric)")
check(S < mpf(S_BOUND.numerator) / S_BOUND.denominator, "numeric S below S_le bound")
print(f"PASS check_white_ledger: gamma>=1429/10000>1/7 exact, c=11429/20000>4/7, "
      f"cube=40000/11429<7/2; White gap gamma 0.006372132 exact; "
      f"gamma(p)~{float(gamma_num):.7f} numeric below White threshold")
