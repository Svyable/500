#!/usr/bin/env python3
"""Independent mirror of the diamond/star mechanism controls.

Shift row (hi, lo) has coefficient pt(hi) - pt(lo).  Diamond paths
a->b->d and a->c->d must give identical coefficient vectors and RHS;
a broken chain (wrong endpoint) must not (falsifier).  Pair-star:
summing pair rows sharing beta gives the star inequality on a concrete
shifted family.  Explicit raises: python3 -O cannot strip checks.
"""
import itertools
import sys


def require(cond, msg):
    if not cond:
        raise AssertionError(msg)


def coeff_shift(hi, lo):
    d = {}
    d[hi] = d.get(hi, 0) + 1
    d[lo] = d.get(lo, 0) - 1
    return {k: v for k, v in d.items() if v}


def add(*ds):
    out = {}
    for d in ds:
        for k, v in d.items():
            out[k] = out.get(k, 0) + v
    return {k: v for k, v in out.items() if v}


def path_coeff(nodes):
    return add(*[coeff_shift(nodes[i + 1], nodes[i])
                 for i in range(len(nodes) - 1)])


def main():
    # Concrete coordinate diamond: increment coord0 then coord1, or reverse.
    a = (0, 2, 4, 6, 8, 10, 12, 14)
    b = (1, 2, 4, 6, 8, 10, 12, 14)
    c = (0, 3, 4, 6, 8, 10, 12, 14)
    d = (1, 3, 4, 6, 8, 10, 12, 14)
    require(path_coeff([a, b, d]) == path_coeff([a, c, d]) == {d: 1, a: -1},
            "diamond coefficient vectors differ")
    # Longer paths telescope to endpoints regardless of intermediates.
    e = (1, 3, 5, 6, 8, 10, 12, 14)
    require(path_coeff([a, b, d, e]) == {e: 1, a: -1}, "telescoping fails")
    # Falsifier: broken chain (wrong endpoint) changes the vector.
    require(path_coeff([a, b]) != path_coeff([a, c]), "broken chain accepted")
    require(path_coeff([a, b, d]) != path_coeff([a, c, e]),
            "wrong-endpoint diamond accepted")
    # Pair-star on the 2-star family (edges meeting {0,1}), r=8 n=25:
    # beta fixed, cs = edges apart from beta with a witness alpha <= beta
    # apart from both (canonical alpha from complement interleaving).
    beta = (3, 7, 11, 15, 17, 19, 21, 23)
    alpha = (1, 5, 9, 13, 16, 18, 20, 22)
    cs = []
    for cand in itertools.combinations(range(25), 8):
        if set(cand) & set(beta) or set(cand) & set(alpha):
            continue
        cs.append(cand)
    # Complement of alpha union beta has 9 points: 9 conflict edges.
    require(len(cs) == 9, f"expected 9 complement edges, got {len(cs)}")
    def x(edge):
        return 1 if edge[0] <= 1 else 0
    require(sum(x(c) for c in cs) + len(cs) * x(beta) <= len(cs),
            "star inequality fails")
    require(sum(x(c) for c in cs) == 8, "star control count wrong")
    # Falsifier arithmetic: if beta were also in the family the star
    # bound would break, so the pair condition is load-bearing.
    require(not (sum(x(c) for c in cs) + len(cs) * 1 <= len(cs)),
            "falsifier arithmetic wrong")
    print("mech ok: diamond/telescoping exact, broken-chain falsifiers "
          "rejected, pair-star holds")
    return 0


if __name__ == "__main__":
    sys.exit(main())
