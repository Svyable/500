#!/usr/bin/env python3
"""Independent exact checker: B_r counting bound + White benchmark.

Positive: Bose-Chowla-type small B3 sets satisfy choose(m+2,3) <= 3N-2.
Falsifier: {1,2,3} is not B3 (1+1+3 = 1+2+2); a non-B3 set can violate
the counting conclusion's injectivity premise.
Boundary: empty/singleton are B_r for all r; f(0,3)=0 by enumeration.
"""
from fractions import Fraction
from itertools import combinations_with_replacement, combinations

def is_br(A, r):
    seen = {}
    for ms in combinations_with_replacement(sorted(A), r):
        s = sum(ms)
        if s in seen and seen[s] != ms:
            return False
        seen[s] = ms
    return True

def check(cond, msg):
    if not cond:
        raise SystemExit(f"FAIL: {msg}")

# Positive controls: all B3 subsets of [1,12] satisfy the bound.
count = 0
for size in range(0, 7):
    for A in combinations(range(1, 13), size):
        if is_br(A, 3):
            count += 1
            m = len(A)
            lhs = (m + 2) * (m + 1) * m // 6
            check(lhs <= 3 * 12 - 2, f"counting bound violated {A}")
            check(m ** 3 <= 18 * 12, f"cube bound violated {A}")
check(count > 50, "too few positive controls")

# General r >= 3 counting on a B4 example found by search in [1,30].
found = None
for A in combinations(range(1, 31), 4):
    if is_br(A, 4):
        found = A
        break
check(found is not None, "no B4 example")
from math import comb
check(comb(4 + 4 - 1, 4) <= 4 * 30 + 1 - 4, "r=4 counting")

# Falsifier / boundary.
check(not is_br({1, 2, 3}, 3), "{1,2,3} must not be B3")
check(is_br(set(), 3) and is_br({7}, 5), "empty/singleton B_r")
check(max((len(A) for A in [()] if is_br(A, 3)), default=0) == 0, "f(0,3)=0")

# White benchmark exact rational arithmetic.
c = Fraction(574636066, 10**9)
check(Fraction(2, 1) / c <= Fraction(15155, 10000) ** 3, "White cube")
check(Fraction(15155, 10000) ** 3 < Fraction(7, 2), "White beats Green cube")
# 1.515464 is below the true cube root: do not claim it as an upper bound.
check(Fraction(1515464, 10**6) ** 3 < Fraction(2, 1) / c, "1.515464 undershoots")

print(f"PASS positive B3 subsets={count} B4 example={found}")
