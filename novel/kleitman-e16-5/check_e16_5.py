#!/usr/bin/env python3
"""Independent audit for E16Five.lean (Kleitman s=5, n=5m+1).

Method differs from the Lean DP: counts here are closed-form binomial
sums; m=1,2 are brute-forced over all masks; the LP bound is verified
by exact rational arithmetic on its four binding partition constraints.
Explicit guards only (no bare assert), so this passes identically
under `python3` and `python3 -O`.

Controls:
  positive  -- |P|, |H^k|, margins at m=1..4 match the Lean numerals;
               brute force at m=1,2 confirms counts and no 5 disjoint
               members for P and every candidate H^k.
  falsifier -- four marked points beat P (65185 > 65116) but contain
               five explicit pairwise disjoint members; mutated margin
               5 at m=3 is rejected (H^0/H^1 attain margin 4 exactly).
  boundary  -- ground weights: P total 5m+4 < 5(m+1), H^k total
               5m(k+1)-1; size-profile LP bound 65323 = 65116 + 207.
"""
from fractions import Fraction
from math import comb


def check(cond, msg):
    if not cond:
        raise SystemExit(f"FAIL: {msg}")


def tail(a, t):
    return sum(comb(a, j) for j in range(max(t, 0), a + 1))


def p_count(m):
    # 3 marked points weight 2, 5m-2 ordinary weight 1, threshold m+1.
    # Split by marked count a=0..3: outside size >= m+1-2a.
    return sum(comb(3, a) * tail(5 * m - 2, m + 1 - 2 * a)
               for a in range(4))


def h_count(m, k):
    # H^k: A = 5m-k-1 points weight k+1, B = k+2 points weight k,
    # threshold m(k+1).
    A, B, thr = 5 * m - k - 1, k + 2, m * (k + 1)
    return sum(
        comb(A, j) * comb(B, t)
        for j in range(A + 1)
        for t in range(B + 1)
        if (k + 1) * j + k * t >= thr
    )


EXPECTED = {
    1: (60, [60, 60], 0),
    2: (2008, [2008, 2008, 2002], 0),
    3: (65116, [65112, 65112, 65058, 65004], 4),
    4: (2092585, [2092512, 2092512, 2091968, 2091424, 2090970], 73),
}

for m, (p, hs, margin) in EXPECTED.items():
    check(p_count(m) == p, f"|P| m={m}: {p_count(m)} != {p}")
    got = [h_count(m, k) for k in range(m + 1)]
    check(got == hs, f"|H^k| m={m}: {got} != {hs}")
    check(p - max(hs) == margin, f"margin m={m}")

# Extended two-valued competitors at m=3, k=0..14: margin still 4.
ext = [h_count(3, k) for k in range(15)]
check(max(ext) == 65112, f"extended H max {max(ext)} != 65112")
check(not all(h + 5 <= 65116 for h in ext),
      "mutated margin 5 must be rejected")

# Ground weights exactly one below / above the strict budget.
for m in range(1, 9):
    check(3 * 2 + (5 * m - 2) == 5 * m + 4, f"P weight m={m}")
    check(5 * m + 4 < 5 * (m + 1), f"P budget m={m}")
    for k in range(m + 1):
        total = (5 * m - k - 1) * (k + 1) + (k + 2) * k
        check(total == 5 * m * (k + 1) - 1, f"H weight m={m} k={k}")

# Brute force m=1,2: counts and no 5 pairwise disjoint members.
def brute(weights, thr):
    n = len(weights)
    fam = [mask for mask in range(1 << n)
           if sum(weights[i] for i in range(n) if mask >> i & 1) >= thr]
    famset = set(fam)
    # DP over masks: best[mask] = max matching using members inside mask.
    best = [0] * (1 << n)
    for mask in range(1 << n):
        low = mask & -mask
        rest = mask ^ low
        val = best[rest]
        sub = rest
        while True:
            if (sub | low) in famset:
                val = max(val, 1 + best[mask ^ (sub | low)])
            if sub == 0:
                break
            sub = (sub - 1) & rest
        best[mask] = val
    return len(fam), (best[(1 << n) - 1] if best[(1 << n) - 1] >= 5 else None)


for m in (1, 2):
    pw = [2, 2, 2] + [1] * (5 * m - 2)
    cnt, five = brute(pw, m + 1)
    check(cnt == p_count(m) and five is None, f"brute P m={m}")
    for k in range(m + 1):
        hw = [k + 1] * (5 * m - k - 1) + [k] * (k + 2)
        cnt, five = brute(hw, m * (k + 1))
        check(cnt == h_count(m, k) and five is None,
              f"brute H m={m} k={k}")

# Falsifier: four marked points beat P but admit a 5-matching.
def wcount(weights, thr):
    from collections import Counter
    c = Counter({0: 1})
    for w in weights:
        d = Counter(c)
        for s, v in c.items():
            d[s + w] += v
        c = d
    return sum(v for s, v in c.items() if s >= thr)


check(wcount([2] * 4 + [1] * 12, 4) == 65185, "four-marked count")
check(65185 > 65116, "four-marked must beat P")
sets = [{0, 1}, {2, 3}, {4, 5, 6, 7}, {8, 9, 10, 11},
        {12, 13, 14, 15}]
weights = [2] * 4 + [1] * 12
check(all(sum(weights[i] for i in s) >= 4 for s in sets),
      "falsifier members meet thr=4")
check(all(not (sets[i] & sets[j])
          for i in range(5) for j in range(i + 1, 5)),
      "falsifier sets pairwise disjoint")
# Same five sets fail P's three-marked weights (third set scores 4,
# first scores 4, second scores 3): threshold/budget load-bearing.
pw = [2, 2, 2] + [1] * 13
check(not all(sum(pw[i] for i in s) >= 4 for s in sets),
      "falsifier sets must fail under P weights")

# Size-profile LP bound, exact rationals.  x_r = fraction of r-sets
# in F.  Averaging over random partitions into 5 blocks of sizes
# (4,3,3,3,3), (4,4,4,2,2), (4,4,4,3,1), (4,4,4,4,0): each gives
# sum of block fractions <= 4 (at most 4 of 5 blocks in F).  With
# x_4 <= 1: x_3 <= 3/4, x_2 <= 1/2, x_1 <= 1/4, x_0 = 0.  Hence
# |F| <= tail(16,4) + C(16,3)(3/4) + C(16,2)(1/2) + 16(1/4) = 65323.
lp = (tail(16, 4) + comb(16, 3) * Fraction(3, 4)
      + comb(16, 2) * Fraction(1, 2) + 16 * Fraction(1, 4))
check(lp == 65323, f"LP bound {lp} != 65323")
check(lp - 65116 == 207, "LP gap must be 207")
# P's own small-set profile, for contrast: triples meeting L, the
# three marked pairs, no singletons/empty.
p_small = (comb(16, 3) - comb(13, 3)) + 3
check(tail(16, 4) + p_small == 65116, "P decomposition")
check(2 ** 16 - 65116 == 420, "P omission budget 420")

print("check_e16_5: PASS (binomial counts m=1..4, extended H k<=14, "
      "brute m=1,2, four-marked falsifier, LP bound 65323 gap 207)")
