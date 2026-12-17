#!/usr/bin/env python3
"""Exact crosscheck: exterior Sidon repair budget = max label-disjoint packing.

For every Sidon A subset of [0,13] and exterior candidate x in [0,14]\\A,
brute-force min cover (rho) and max pairwise label-disjoint packing of the
mixed certificates; assert equality. Controls: interior triangle packing 1
< cover 2 (falsifier), empty certificate list 0 = 0 (boundary).
"""
import itertools
import sys

if not __debug__:
    raise SystemExit("refusing to run under python -O: guards must stay live")


def is_sidon(A):
    seen = {}
    for i, a in enumerate(A):
        for b in A[i:]:
            s = a + b
            if s in seen and seen[s] != (a, b):
                return False
            seen[s] = (a, b)
    return True


def collisions(A, x):
    out = []
    for h in A:
        for lo in A:
            for hi in A:
                if lo <= hi and x + h == lo + hi:
                    out.append((h, lo, hi))
    return sorted(set(out))


def min_cover(L):
    labels = sorted({v for c in L for v in c})
    for k in range(len(labels) + 1):
        for D in itertools.combinations(labels, k):
            if all(any(v in c for v in D) for c in L):
                return k
    raise AssertionError("unreachable")


def max_packing(L):
    best = 0
    for r in range(len(L) + 1):
        for P in itertools.combinations(L, r):
            if all(not (set(a) & set(b))
                   for a, b in itertools.combinations(P, 2)):
                best = max(best, r)
    return best


def main():
    # Falsifier control: interior triangle, packing 1 < cover 2.
    tri = [(0, 2, 2), (2, 3, 3), (3, 0, 7)]
    assert max_packing(tri) == 1 and min_cover(tri) == 2, "triangle control"
    # Boundary control.
    assert max_packing([]) == 0 and min_cover([]) == 0, "boundary control"
    # Positive control: powers of two, exterior x=0.
    L = collisions([1, 2, 4, 8, 16], 0)
    assert min_cover(L) == max_packing(L) >= 1, ("positive control", L)

    n_ext = n_nonempty = 0
    for mask in range(1 << 14):
        A = [i for i in range(14) if mask >> i & 1]
        if not is_sidon(A):
            continue
        for x in range(15):
            if x in A:
                continue
            if not (all(x < a for a in A) or all(a < x for a in A)):
                continue
            n_ext += 1
            L = collisions(A, x)
            if L:
                n_nonempty += 1
            rho, pack = min_cover(L), max_packing(L)
            assert rho == pack, (A, x, L, rho, pack)
    print(f"PASS {n_ext} exterior candidates ({n_nonempty} nonempty); "
          "rho = max packing everywhere; triangle gap 1<2; boundary 0=0")
    return 0


if __name__ == "__main__":
    sys.exit(main())
