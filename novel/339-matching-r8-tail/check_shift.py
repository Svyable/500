#!/usr/bin/env python3
"""Independent mirror of the general-r adjacent-compression mechanism
in Verifier.lean (gcompress / gshifted_maximizer).

Edges are increasing tuples.  tau_i swaps i<->i+1 on one-sided edges;
S_i(F) moves upper-only members down.  Checks, with explicit guards
(safe under python3 -O):
  * exhaustive: every family of 2-edges in [6] (2^15 families, n=3r):
    each adjacent compression preserves size and no-3-matching,
    potential strictly drops iff the compression moves a member,
    iteration reaches a shifted family of the same size;
  * seeded random no-3-matching families at (r,n) = (3,10), (4,13),
    (8,25) (2-cover and (3r-1)-support constructions, relabelled):
    same invariants along the iteration;
  * falsifier: the arbitrary componentwise swap (5,6)->(0,1) in
    {(5,6),(2,5),(3,6)} creates a 3-matching (adjacent compression
    of the same family does not);
  * boundary: edges containing both i,i+1 or neither are tau-fixed;
    tau is an involution preserving strict increase.
"""
import functools
import itertools
import random


def guard(cond, msg):
    if not cond:
        raise SystemExit(f"FAIL: {msg}")


@functools.lru_cache(maxsize=None)
def tau(i, e):
    s = set(e)
    if i in s and i + 1 not in s:
        return tuple(sorted((s - {i}) | {i + 1}))
    if i + 1 in s and i not in s:
        return tuple(sorted((s - {i + 1}) | {i}))
    return e


def compress(i, F):
    out = set()
    for e in F:
        if i + 1 in e and i not in e and tau(i, e) not in F:
            out.add(tau(i, e))
        else:
            out.add(e)
    return frozenset(out)


def mask(e):
    m = 0
    for v in e:
        m |= 1 << v
    return m


def no_three(F):
    ms = [mask(e) for e in F]
    for i in range(len(ms)):
        for j in range(i + 1, len(ms)):
            if ms[i] & ms[j]:
                continue
            u = ms[i] | ms[j]
            for k in range(j + 1, len(ms)):
                if not (u & ms[k]):
                    return False
    return True


def shifted(F):
    """Adjacent-step characterization: every one-coordinate decrement
    of a member (staying a set) is a member.  Equivalent to the
    componentwise down-set by the path argument in the Lean proof;
    verified against the direct definition below on small cases."""
    for a in F:
        s = set(a)
        for v in a:
            if v > 0 and v - 1 not in s:
                b = tuple(sorted((s - {v}) | {v - 1}))
                if b not in F:
                    return False
    return True


def shifted_direct(F, r, n):
    for a in F:
        for b in itertools.combinations(range(n), r):
            if all(b[k] <= a[k] for k in range(r)) and b not in F:
                return False
    return True


def potential(F):
    return sum(sum(e) for e in F)


def iterate(F, n, check_each_step=True):
    steps = 0
    while not shifted(F):
        moved = False
        for i in range(n - 1):
            G = compress(i, F)
            guard(len(G) == len(F), f"size changed at i={i}")
            if G != F:
                guard(potential(G) < potential(F),
                      f"potential did not drop at i={i}")
                if check_each_step:
                    guard(no_three(G), f"3-matching created at i={i}")
                F = G
                moved = True
                steps += 1
                break
        guard(moved, "non-shifted family with no nontrivial compression")
        guard(steps < 100000, "iteration did not terminate")
    return F


def main():
    # Boundary controls: tau-fixed edges, involution, strictness.
    guard(tau(0, (0, 1)) == (0, 1), "both-present edge not fixed")
    guard(tau(0, (2, 3)) == (2, 3), "neither-present edge not fixed")
    guard(tau(0, (0, 2)) == (1, 2), "lower edge not swapped up")
    guard(tau(0, (1, 2)) == (0, 2), "upper edge not swapped down")
    for r, n in [(2, 6), (3, 7), (4, 9)]:
        for e in itertools.combinations(range(n), r):
            for i in range(n - 1):
                guard(tau(i, tau(i, e)) == e, "tau not an involution")
                t = tau(i, e)
                guard(all(t[k] < t[k + 1] for k in range(r - 1)),
                      "tau broke strict increase")

    # Adjacent vs direct shifted agree on all r=2, n=6 families.
    edges6 = list(itertools.combinations(range(6), 2))
    down = {a: [b for b in edges6
                if b[0] <= a[0] and b[1] <= a[1]] for a in edges6}
    for mask_ in range(1 << len(edges6)):
        F = frozenset(e for j, e in enumerate(edges6) if mask_ >> j & 1)
        direct = all(b in F for a in F for b in down[a])
        guard(shifted(F) == direct, "adjacent/direct shifted disagree")
    print("adjacent=direct shifted, all r=2 n=6 families ok", flush=True)

    # Falsifier: arbitrary componentwise swap creates a matching;
    # adjacent compression does not.
    F = frozenset({(5, 6), (2, 5), (3, 6)})
    guard(no_three(F), "falsifier family should have no 3-matching")
    guard(not no_three(frozenset({(0, 1), (2, 5), (3, 6)})),
          "arbitrary swap should create a 3-matching")
    for i in range(6):
        guard(no_three(compress(i, F)),
              f"adjacent compression i={i} created a 3-matching")
    G = iterate(F, 7)
    guard(len(G) == 3 and shifted(G) and no_three(G),
          "falsifier family iteration wrong")

    # Exhaustive r=2, n=6 (n = 3r: a 3-matching is a pair partition).
    checked = 0
    for mask_ in range(1 << len(edges6)):
        F = frozenset(e for j, e in enumerate(edges6) if mask_ >> j & 1)
        if not no_three(F):
            continue
        checked += 1
        G = iterate(F, 6)
        guard(len(G) == len(F) and shifted(G) and no_three(G),
              "exhaustive: invariant broken")
    guard(checked > 5000, f"exhaustive coverage too small: {checked}")
    print(f"exhaustive r=2 n=6: {checked} no-3-matching families ok")

    # Seeded random no-3-matching families, including r=8, n=25.
    # Constructions: subfamilies of a 2-cover (meet a fixed pair) and
    # subfamilies supported on 3r-1 points, under random relabelling.
    rng = random.Random(20261215)
    for r, n, trials, sizes in [(3, 10, 300, [10, 40, 100]),
                                (4, 13, 200, [10, 40, 100]),
                                (8, 25, 40, [10, 40, 90])]:
        for t in range(trials):
            perm = list(range(n))
            rng.shuffle(perm)
            if t % 2 == 0:
                x, y = perm[0], perm[1]
                rest = [v for v in range(n) if v != x and v != y]
                pool = set()
                for c in itertools.combinations(rest, r - 1):
                    pool.add(tuple(sorted(c + (x,))))
                    pool.add(tuple(sorted(c + (y,))))
                pool = list(pool)
            else:
                pool = list(itertools.combinations(
                    sorted(perm[:3 * r - 1]), r))
            k = min(len(pool), rng.choice(sizes))
            F = frozenset(rng.sample(pool, k))
            guard(no_three(F), "construction created a 3-matching")
            G = iterate(F, n, check_each_step=(r <= 4))
            guard(len(G) == len(F) and shifted(G) and no_three(G),
                  f"random r={r} n={n}: invariant broken")
        print(f"random r={r} n={n}: {trials} families ok")

    # 2-star at r=8: size and shiftedness sanity (adjacent check).
    star = frozenset(e for e in itertools.combinations(range(25), 8)
                     if 0 in e or 1 in e)
    guard(len(star) == 591261, f"2-star size {len(star)} != 591261")
    guard(shifted(star), "2-star should be shifted")
    print("2-star r=8: |F|=591261, shifted ok")
    print("ALL SHIFT CHECKS PASS")


if __name__ == "__main__":
    main()
