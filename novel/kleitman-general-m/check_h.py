#!/usr/bin/env python3
"""Independent audit for HCompetitors.lean.

Method differs from the Lean DP (`countGE` recursion): counts here
are closed-form binomial sums, and small cases are brute-forced
over all characteristic vectors.  Explicit guards only (no bare
assert), so this passes identically under `python3` and
`python3 -O`.

Controls:
  positive  -- |P|, |H^k|, margins at m=3,4,5,6 match the Lean
               numerals; brute force at m=1,2 confirms counts and
               no-4-disjoint for P and every H^k.
  falsifier -- mutated margin (1141 at m=5) is rejected; a weighted
               family with total = 4t (boundary) DOES contain 4
               pairwise disjoint members, so `wtotal < 4t` in
               `Wfam_no4_of_total_lt` cannot be weakened to `<=`;
               P with threshold lowered to m also contains an
               explicit 4-matching at m=5.
  boundary  -- H^0 attains the m=5 margin exactly (1140 sharp);
               ground weight of H^k is exactly 4*m*(k+1)-1.
"""
from math import comb


def check(cond, msg):
    if not cond:
        raise SystemExit(f"FAIL: {msg}")


def tail(a, t):
    return sum(comb(a, j) for j in range(max(t, 0), a + 1))


def p_count(m):
    # |P| = S(4m-1, m+1) + 2 S(4m-1, m-1) + S(4m-1, m-3)
    return tail(4 * m - 1, m + 1) + 2 * tail(4 * m - 1, m - 1) + tail(4 * m - 1, m - 3)


def h_count(m, k):
    # H^k: A = 4m-k-1 points weight k+1, B = k+2 points weight k,
    # threshold m(k+1).  Sum over (#taken in A, #taken in B).
    A, B, thr = 4 * m - k - 1, k + 2, m * (k + 1)
    return sum(
        comb(A, j) * comb(B, t)
        for j in range(A + 1)
        for t in range(B + 1)
        if (k + 1) * j + k * t >= thr
    )


EXPECTED = {
    3: (7936, [7924, 7924, 7897, 7870], 12),
    4: (128888, [128768, 128768, 128560, 128352, 128188], 120),
    5: (2078148, [2077008, 2077008, 2075308, 2073608, 2072258, 2071258], 1140),
    6: (33386850, [33376224, 33376224, 33361860, 33347496, 33336039,
                    33327489, 33321302], 10626),
}

for m, (p, hs, margin) in EXPECTED.items():
    check(p_count(m) == p, f"|P| m={m}: {p_count(m)} != {p}")
    got = [h_count(m, k) for k in range(m + 1)]
    check(got == hs, f"|H^k| m={m}: {got} != {hs}")
    check(p - max(hs) == margin, f"margin m={m}")
    check(all(h + margin <= p for h in hs), f"margin bound m={m}")

# Boundary: margin sharp at m=5 (H^0 attains it); mutated margin fails.
check(h_count(5, 0) + 1140 == p_count(5), "m=5 margin sharp")
check(not all(h + 1141 <= p_count(5) for h in EXPECTED[5][1]),
      "mutated margin 1141 must be rejected")

# Ground weights exactly one below 4 * threshold.
for m in range(1, 9):
    for k in range(m + 1):
        total = (4 * m - k - 1) * (k + 1) + (k + 2) * k
        check(total == 4 * m * (k + 1) - 1, f"H ground weight m={m} k={k}")
    check(2 * 2 + (4 * m - 1) * 1 == 4 * m + 3, f"P ground weight m={m}")

# Brute force, m=1,2: counts and no 4 pairwise disjoint members.
def brute(weights, thr):
    n = len(weights)
    fam = [mask for mask in range(1 << n)
           if sum(weights[i] for i in range(n) if mask >> i & 1) >= thr]
    # Backtracking search for 4 pairwise disjoint members (prunes on
    # the used-mask; naive combinations(fam, 4) is far too slow).
    seen = set()

    def search(start, used, chosen):
        if chosen == 4:
            return ()
        key = (start, used, chosen)
        if key in seen:
            return None
        for i in range(start, len(fam)):
            if fam[i] & used == 0:
                rest = search(i + 1, used | fam[i], chosen + 1)
                if rest is not None:
                    return (fam[i],) + rest
        seen.add(key)
        return None

    return len(fam), search(0, 0, 0)

for m in (1, 2):
    pw = [2, 2] + [1] * (4 * m - 1)
    cnt, quad = brute(pw, m + 1)
    check(cnt == p_count(m) and quad is None, f"brute P m={m}")
    for k in range(m + 1):
        hw = [k + 1] * (4 * m - k - 1) + [k] * (k + 2)
        cnt, quad = brute(hw, m * (k + 1))
        check(cnt == h_count(m, k) and quad is None,
              f"brute H m={m} k={k}")

# Falsifier: total = 4t boundary admits a 4-matching (weights all 1,
# t = 1, singletons), so `< 4t` cannot become `<= 4t`.
cnt, quad = brute([1, 1, 1, 1], 1)
check(quad is not None, "total=4t must admit 4 disjoint members")

# Falsifier: P at m=5 with threshold lowered 6 -> 5 admits an
# explicit 4-matching: {s0+3 ord}, {s1+3 ord}, {5 ord}, {5 ord}.
weights = [2, 2] + [1] * 19
sets = [{0, 2, 3, 4}, {1, 5, 6, 7}, {8, 9, 10, 11, 12},
        {13, 14, 15, 16, 17}]
check(all(sum(weights[i] for i in s) >= 5 for s in sets),
      "lowered-threshold members meet thr=5")
check(all(not (sets[i] & sets[j])
          for i in range(4) for j in range(i + 1, 4)),
      "lowered-threshold sets pairwise disjoint")
check(not all(sum(weights[i] for i in s) >= 6 for s in sets),
      "same sets must fail thr=6 (threshold is load-bearing)")

print("check_h: PASS (binomial counts m=3..6, brute m=1,2, "
      "sharp margin, total=4t and lowered-threshold falsifiers)")
