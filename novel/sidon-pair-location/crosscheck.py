#!/usr/bin/env python3
"""Independent brute-force cross-check of the ownership-ledger claims.

Re-derives everything from scratch (no shared code with the Lean file):
for every subset of {0..9}, checks that
  * Sidon (by the unordered-pair-sum definition) <=> sum locations distinct,
  * Sidon => difference locations distinct,
  * |sum locations| + |diff locations| == k^2 exactly,
  * translation shifts sum locations by 2t and fixes diff locations.
Plus positive / falsifier / boundary controls mirroring the Lean tests.
Guards survive `python3 -O` (explicit raises, no bare asserts).
"""
import itertools
import sys


def check(cond, msg):
    if not cond:
        raise SystemExit(f"FAIL: {msg}")


def pairs_with_rep(A):
    return [(A[i], A[j]) for i in range(len(A)) for j in range(i, len(A))]


def strict_pairs(A):
    return [(A[i], A[j]) for i in range(len(A)) for j in range(i + 1, len(A))]


def sum_locs(A):
    return [a + b for a, b in pairs_with_rep(A)]


def diff_locs(A):
    return [b - a for a, b in strict_pairs(A)]


def is_sidon(A):
    seen = {}
    for a, b in pairs_with_rep(A):
        s = a + b
        if s in seen and seen[s] != (a, b):
            return False
        seen[s] = (a, b)
    return True


def main():
    n_sub = n_sidon = 0
    for r in range(11):
        for A in itertools.combinations(range(10), r):
            A = list(A)
            n_sub += 1
            k = len(A)
            sl, dl = sum_locs(A), diff_locs(A)
            check(len(sl) + len(dl) == k * k, f"ledger total {A}")
            check(len(sl) == k * (k + 1) // 2, f"sum ledger size {A}")
            check(len(dl) == k * (k - 1) // 2, f"diff ledger size {A}")
            sid = is_sidon(A)
            check(sid == (len(set(sl)) == len(sl)),
                  f"sidon iff sum-ownership {A}")
            if sid:
                n_sidon += 1
                check(len(set(dl)) == len(dl), f"diff ownership {A}")
            for t in (1, 10):
                B = [a + t for a in A]
                check(sum_locs(B) == [s + 2 * t for s in sl],
                      f"sum translation {A} t={t}")
                check(diff_locs(B) == dl, f"diff translation {A} t={t}")
                check(is_sidon(B) == sid, f"sidon translation {A} t={t}")

    # Positive / falsifier / boundary controls (mirror the Lean examples).
    check(is_sidon([0, 1, 4, 6]), "positive [0,1,4,6]")
    check(len(sum_locs([0, 1, 4, 6])) == 10, "positive sum ledger 10")
    check(len(diff_locs([0, 1, 4, 6])) == 6, "positive diff ledger 6")
    check(not is_sidon([0, 1, 2]), "falsifier [0,1,2] (0+2=1+1)")
    check(is_sidon([]) and is_sidon([7]), "boundary [] and [7]")
    # Duplicate element: position-pair sums collide, checker must reject.
    check(len(set(sum_locs([7, 7]))) != len(sum_locs([7, 7])),
          "boundary [7,7] rejected")

    print(f"crosscheck OK: {n_sub} subsets of {{0..9}}, "
          f"{n_sidon} Sidon, all ledger/translation claims hold")
    return 0


if __name__ == "__main__":
    sys.exit(main())
