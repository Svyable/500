#!/usr/bin/env python3
"""Exact/numeric controls for the donor alpha(k) formula. Survives -O."""
from fractions import Fraction
from math import sqrt

def alpha(k):
    return 2 - k / (2 * k - 117 - sqrt(2) / (10000 * k))

# Positive: k >= 235 lands in (4/3, 3/2), approaching 3/2 from below.
for k in (235, 236, 1000, 10**6):
    a = alpha(k)
    if not (4 / 3 < a < 3 / 2):
        raise SystemExit(f"FAIL range k={k} alpha={a}")
# Boundary: alpha(235) value pinned.
if abs(alpha(235) - 1.33428) > 1e-4:
    raise SystemExit(f"FAIL boundary alpha(235)={alpha(235)}")
# Falsifier: small k escapes the interval (hypothesis k>=235 load-bearing).
if 4 / 3 < alpha(118) < 3 / 2:
    raise SystemExit("FAIL falsifier: alpha(118) unexpectedly in (4/3,3/2)")
# Exact rational sandwich: sqrt2 in (14142/10000, 14143/10000) gives
# alpha(235) strictly between two explicit rationals, both in (4/3, 3/2).
lo = 2 - Fraction(235, 1) / (470 - 117 - Fraction(14142, 10000) / (10000 * 235))
hi = 2 - Fraction(235, 1) / (470 - 117 - Fraction(14143, 10000) / (10000 * 235))
if not (Fraction(4, 3) < hi < lo < Fraction(3, 2)):
    raise SystemExit(f"FAIL sandwich {hi} {lo}")
print("check_alpha PASS alpha(235)=", alpha(235))
