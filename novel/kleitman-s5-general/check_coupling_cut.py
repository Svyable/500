#!/usr/bin/env python3
"""Independent audit for the s=5, m=4 layer-coupling cut.

Recomputes, without Lean:
- layer sizes and the candidate |P| = 2092585 profile;
- disjoint-omitted-pair counting constants in layers 3 and 2, giving
  quadratic couplings (p3-514)*p3 <= 160*t and
  (p2-39)*p2 <= 30*t/17 + 45*o6/34, hence the linear cuts used in
  CouplingCut.lean;
- the resulting ceiling 2094646 (gap 2061, was 2225) by exact scan
  over t = omitted 5-sets;
- controls: profile-only ceiling profile violates both cuts
  (falsifier), boundary profile attains 2094646 (method sharpness),
  candidate P satisfies all constraints (positive), disjoint-pair
  lower bounds verified by brute force on concrete families.

Explicit raises only; safe under python3 -O.
"""
from fractions import Fraction as Fr
from itertools import combinations
from math import comb, isqrt


def check(cond, msg):
    if not cond:
        raise AssertionError(msg)


# Layer sizes at n = 21 and tail.
C = [comb(21, k) for k in range(22)]
check(C[2] == 210 and C[3] == 1330 and C[4] == 5985, "layer sizes 2,3,4")
check(C[5] == 20349 and C[6] == 54264, "layer sizes 5,6")
check(sum(C[7:]) == 2014992, "tail k>=7")

# Candidate P profile (from check_shifted_bound.py enumeration):
# omitted o = [1,21,210,1275,3060,0,...], present p_k = C_k - o_k.
pP = {0: 0, 1: 0, 2: 0, 3: 55, 4: 2925, 5: 20349, 6: 54264}
check(2014992 + sum(pP[k] for k in range(7)) == 2092585, "|P| from profile")

# --- Layer 3 coupling -------------------------------------------------
# Partitions of type (5,5,5,3,3).  a = omitted triple blocks, b = omitted
# 5-blocks; No5 gives a + b >= 1.  Averaging: E[a] = 2*o3/1330,
# E[b] = 3*t/20349.  #(a=2)/N = D3 / (#disjoint triple pairs), and
# sum(a-1) >= #(a=2) - #(a=0) >= #(a=2) - sum(b).  Hence
#   D3/542640 <= o3/665 - 1 + t/6783.
disj_triple_pairs = C[3] * comb(18, 3) // 2
check(disj_triple_pairs == 542640, "disjoint triple pairs")
check(Fr(disj_triple_pairs, 665) == 816, "542640/665 = 816")
check(Fr(disj_triple_pairs * 3, 20349) == 80, "542640*3/20349 = 80")
# Each triple meets at most 513 other triples (1330 - 1 - C(18,3)).
check(C[3] - 1 - comb(18, 3) == 513, "triple intersecting bound")
# D3 >= o3*(o3-514)/2, so o3*(o3-514) <= 1632*(o3-665) + 160*t,
# i.e. (o3-816)*(o3-1330) <= 160*t, i.e. (p3-514)*p3 <= 160*t.
for o3 in range(0, 1331):
    lhs = o3 * (o3 - 514) - 1632 * (o3 - 665)
    p3 = 1330 - o3
    check(lhs == (p3 - 514) * p3, f"layer3 algebra o3={o3}")
# Linear cut: p3 <= 514 trivial; p3 >= 515 => p3-514 <= 160*t/515 <= t/3.
check(Fr(160, 515) <= Fr(1, 3), "layer3 linear coefficient")
check(3 * 514 == 1542, "layer3 cut constant")

# --- Layer 2 coupling -------------------------------------------------
# Partitions of type (2,2,5,6,6).  a = omitted pair blocks, b = omitted
# among (5,6,6); a + b >= 1.  E[a] = 2*o2/210, E[b] = t/20349 + 2*o6/54264.
# #(a=2)/N = D2 / (#disjoint pair-pairs); same excess argument:
#   D2/17955 <= o2/105 - 1 + t/20349 + 2*o6/54264.
disj_pair_pairs = C[2] * comb(19, 2) // 2
check(disj_pair_pairs == 17955, "disjoint pair-pairs")
check(C[2] - 1 - comb(19, 2) == 38, "pair intersecting bound")
# D2 >= o2*(o2-39)/2 gives p2*(p2-39) <= 30*t/17 + 45*o6/34.
check(Fr(2 * disj_pair_pairs, 20349) == Fr(30, 17), "layer2 t coefficient")
check(Fr(4 * disj_pair_pairs, 54264) == Fr(45, 34), "layer2 o6 coefficient")
for o2 in range(0, 211):
    lhs = o2 * (o2 - 39) - 342 * o2 + 35910
    p2 = 210 - o2
    check(lhs == p2 * (p2 - 39), f"layer2 algebra o2={o2}")
# Linear cut: p2 <= 39 trivial; p2 >= 40 =>
# p2-39 <= (30*t/17 + 45*o6/34)/40 <= (t+o6)/22.
check(Fr(30, 17 * 40) <= Fr(1, 22) and Fr(45, 34 * 40) <= Fr(1, 22),
      "layer2 linear coefficients")
check(22 * 39 == 858, "layer2 cut constant")

# --- Brute-force disjoint-pair lower bounds on concrete families ------
def disjoint_pairs(family):
    fam = [set(s) for s in family]
    return sum(1 for i in range(len(fam)) for j in range(i + 1, len(fam))
               if fam[i].isdisjoint(fam[j]))


triples_top16 = list(combinations(range(5, 21), 3))
check(len(triples_top16) == 560, "top16 triples")
check(disjoint_pairs(triples_top16) >= 560 * (560 - 514) // 2,
      "D3 lower bound brute")
pairs_top11 = list(combinations(range(10, 21), 2))
check(len(pairs_top11) == 55, "top11 pairs")
check(disjoint_pairs(pairs_top11) >= 55 * (55 - 39) // 2,
      "D2 lower bound brute")

# --- Ceiling scan ------------------------------------------------------
# For each t, maximize present counts under profile constraints plus
# quadratic couplings.  o6 > 0 trades 1-for-<=1/22 in p2 (linear cut),
# and p0 = 1 forces p6 <= 8*t, so o6 = p0 = 0 is optimal except
# possibly huge t, where the t-loss already dominates; scan both.
best = (0, None)
for t in range(0, 20350):
    x5 = Fr(20349 - t, 20349)
    p4 = int(5985 * (4 - x5) // 4)
    p3 = min(1330, int(1330 * (4 - 3 * x5) // 2))
    p3 = min(p3, (514 + isqrt(514 * 514 + 640 * t)) // 2)
    while (p3 - 514) * p3 > 160 * t:
        p3 -= 1
    p1 = min(21, int(21 * (4 - 4 * x5) // 1))
    for o6, p0 in ((0, 0), (0, 1)):
        if p0 and 3 * x5 + 1 + 1 > 4:
            continue
        p2 = min(210, int(210 * (4 - 3 * x5 - Fr(p4, 5985)) // 1))
        while p2 > 39 and p2 * (p2 - 39) > Fr(30, 17) * t + Fr(45, 34) * o6:
            p2 -= 1
        total = 2014992 + (54264 - o6) + (20349 - t) + p4 + p3 + p2 + p1 + p0
        if total > best[0]:
            best = (total, (t, o6, p4, p3, p2, p1, p0))
check(best[0] == 2094646, f"ceiling scan {best}")
check(best[0] - 2092585 == 2061, "new gap 2061")

# --- Controls -----------------------------------------------------------
# Falsifier: old profile ceiling profile violates both linear cuts.
check(3 * 665 > 1542 and 22 * 52 > 858, "profile ceiling violates cuts")
check(2014992 + 54264 + 20349 + 4488 + 665 + 52 == 2094810, "old ceiling")
# Boundary: new ceiling profile satisfies profile constraints and cuts.
check(Fr(20349, 20349) + 4 * Fr(4488, 5985) <= 4, "boundary (5,4,4,4,4)")
check(3 + 2 * Fr(514, 1330) <= 4, "boundary (5,5,5,3,3)")
check(3 + Fr(4488, 5985) + Fr(39, 210) <= 4, "boundary (5,5,5,4,2)")
check(3 * 514 <= 1542 and 22 * 39 <= 858, "boundary cuts tight")
# Positive: candidate P satisfies cuts with slack.
check(3 * pP[3] <= 1542 and 22 * pP[2] <= 858, "P satisfies cuts")

print("PASS check_coupling_cut ceiling=2094646 gap=2061")
