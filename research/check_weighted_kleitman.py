#!/usr/bin/env python3
"""Independent controls for research/WeightedKleitman.lean.

Re-derives, from scratch, the two-heavy-point family counts that the
Lean cardinality adapter proves, the margin identity it composes
with, and the threshold-sharpness falsifier.  Brute force for
m <= 4; exact binomial tails for m = 5 and the margin identity.
Exits nonzero on any mismatch, including under `python3 -O`.
"""
from itertools import combinations
from math import comb


def check(cond, msg):
    if not cond:
        raise SystemExit(f"FAIL: {msg}")


def tail(n, j):
    return sum(comb(n, i) for i in range(j, n + 1))


def family_count_bruteforce(m, threshold=None):
    n = 4 * m + 1
    t = m + 1 if threshold is None else threshold
    count = 0
    for r in range(n + 1):
        for e in combinations(range(n), r):
            if len(e) + len(set(e) & {0, 1}) >= t:
                count += 1
    return count


def family_count_formula(m):
    n = 4 * m - 1
    return tail(n, m + 1) + 2 * tail(n, m - 1) + tail(n, max(m - 3, 0))


def main():
    # Positive controls: brute force vs closed form vs Lean values.
    expected = {1: 28, 3: 7936, 4: 128888}
    for m in range(1, 5):
        brute = family_count_bruteforce(m)
        formula = family_count_formula(m)
        check(brute == formula, f"m={m}: brute {brute} != formula {formula}")
        if m in expected:
            check(brute == expected[m], f"m={m}: {brute} != {expected[m]}")
    check(family_count_formula(5) == 2078148, "m=5 candidate count")

    # Margin identity composed in twoPointFamily_card_margin (m = k+3).
    for k in range(0, 7):
        n = 4 * k + 11
        lhs = tail(n, k + 4) + 2 * tail(n, k + 2) + tail(n, k)
        rhs = 4 * tail(n, k + 3) + comb(n, k + 1) + comb(n, k)
        check(lhs == rhs, f"margin identity fails at k={k}")
        # Negative control: the identity is not off by one either way.
        check(lhs != rhs + 1 and lhs != rhs - 1, f"margin slack at k={k}")
        # Beats-one-triple comparison.
        triple = tail(n, k + 4) + tail(n, k + 3) + tail(n, k + 1) + tail(n, k)
        check(triple < lhs, f"one-triple comparison fails at k={k}")

    # Falsifier: threshold m (instead of m+1) at m=3 admits four
    # pairwise disjoint members, each meeting the lowered threshold.
    members = [{0, 2}, {1, 3}, {4, 5, 6}, {7, 8, 9}]
    for e in members:
        check(len(e) + len(e & {0, 1}) >= 3, f"falsifier member {e} too small")
        check(len(e) + len(e & {0, 1}) < 4, f"falsifier member {e} meets m+1")
    for i in range(4):
        for j in range(i + 1, 4):
            check(not (members[i] & members[j]), "falsifier members not disjoint")
    # And the lowered-threshold family is strictly larger.
    check(family_count_bruteforce(3, threshold=3) > 7936,
          "lowered threshold should enlarge the family")

    print("PASS: counts m=1..5, margin k=0..6, threshold falsifier")


if __name__ == "__main__":
    main()
