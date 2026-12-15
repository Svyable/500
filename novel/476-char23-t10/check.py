#!/usr/bin/env python3
"""Independent checker: coefficient arithmetic + T(10) bad-triple counts.

Positive controls: certified 31-code has 0 bad triples; three-mark
coefficients factor as claimed.  Falsifier controls: duplicated word
creates bad triples; a wrong gcd claim is rejected.  Boundary controls:
profile bounds at m=32 and m=40.  Explicit guards (no bare assert), so
the checker also passes under `python3 -O`.
"""
import itertools
import math
import sys


def guard(cond, msg):
    if not cond:
        print(f"FAIL: {msg}", file=sys.stderr)
        sys.exit(1)


def digits(w):
    return [(w // 3 ** i) % 3 for i in range(10)]


def bad_count(code):
    dig = [digits(w) for w in code]
    bad = 0
    for i, j, k in itertools.combinations(range(len(code)), 3):
        if not any(len({dig[i][t], dig[j][t], dig[k][t]}) == 3
                   for t in range(10)):
            bad += 1
    return bad


CODE31 = [0, 2257, 4067, 4424, 5692, 7038, 10312, 12047, 13725, 17449,
          18401, 21003, 21680, 22233, 25650, 27413, 28920, 32735, 33605,
          35229, 38926, 40405, 41241, 42471, 44466, 47434, 49394, 50424,
          54571, 55747, 57111]
CODE32NEAR = [0, 2257, 4274, 4424, 5279, 7038, 10628, 10798, 13725, 15748,
              18328, 18608, 21003, 22233, 25336, 27170, 28920, 31780,
              32211, 34091, 35229, 39294, 40873, 44466, 46966, 47559,
              49185, 50424, 54570, 56081, 56423, 57111]

# Positive controls.
guard(bad_count(CODE31) == 0, "31-code must have 0 bad triples")
guard(len(CODE32NEAR) == 32 and len(set(CODE32NEAR)) == 32,
      "32-near set must have 32 distinct words")
guard(bad_count(CODE32NEAR) == 7, "32-near set must have exactly 7 bad triples")

# Falsifier controls.
guard(bad_count([0] + CODE31) != 0, "duplicated word must create bad triples")
guard(math.gcd(829440, 165888) != 82944, "wrong gcd must be rejected")

# Coefficient arithmetic (lists from coeff_search.cpp; see README).
guard(829440 == 2 ** 11 * 405 and 165888 == 2 ** 11 * 81, "2-adic factor")
guard(829440 == 3 ** 4 * 10240 and 165888 == 3 ** 4 * 2048, "3-adic factor")
guard(199065600 == 2 ** 15 * 3 ** 5 * 5 ** 2, "Onn l(6) factorisation")
tables = {
    2: ([5308416, 1327104], 1327104),
    3: ([829440, 165888], 165888),
    4: ([125952, 24576, 10752, -3072, 33792], 1536),
    5: ([16896, 6144, -1536, -4608, 4608, 6144, 1536], 1536),
    # Complete eleven-type six-mark table (order 1^6, 2, 3, 2^2, 4,
    # 3+2, 5+1, 2^3, 4+2, 3^2, 6); gcd 64, not the 128 of the old
    # eight-representative sublist omitting 5+1, 4+2, 3+2+1.
    6: ([1536, 1536, 0, -1024, 256, -1152, 576, 6144, 768, 5376, -384], 64),
}
for m, (coeffs, g) in tables.items():
    actual = 0
    for c in coeffs:
        actual = math.gcd(actual, c)
    guard(actual == g, f"m={m} gcd must be {g}, got {actual}")
    guard(g % 2 == 0, f"m={m} gcd must be divisible by 2")
    if m < 6:
        guard(g % 3 == 0, f"m={m} gcd must be divisible by 3")
divided4 = [c // 1536 for c in tables[4][0]]
guard(all(c % 3 == 1 for c in divided4),
      "four-mark divided coefficients must all be 1 mod 3")
divided6 = [c // 64 for c in tables[6][0]]
guard([c % 2 for c in divided6] == [0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0],
      "six-mark divided coefficients: only 5+1 odd (C5, not hafnian)")
guard(divided6[7] == 96 and divided6[10] == -6,
      "hafnian and 6-cycle divided coefficients even")
guard([c % 3 for c in tables[6][0]] == [0, 0, 0, 2, 1, 0, 0, 0, 0, 0, 0],
      "six-mark coefficients mod 3: double-transposition and 4-cycle survive")

# Boundary controls: profile bounds.
for m in (32, 40):
    guard(m - 27 >= 5, f"m={m} lower profile bound")
guard(360 - 6 * 140 + 12 * 40 == 0, "m=40 moment defect")
guard(390 - 6 * 130 + 12 * 39 == 78, "m=39 moment defect")

print("ALL CHECKS PASSED")
