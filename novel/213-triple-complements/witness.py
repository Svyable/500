"""Print an extremal binary matrix or check an interval. Standard Python only."""

from argparse import ArgumentParser
from collections import Counter
from itertools import combinations, islice
from math import comb


def make(m, n, a):
    """Return zero sets with multiplicity, plus the predicted number of ones."""
    c = a * comb(m, 2)
    if a < 0 or m < 6 or n < max(3, c):
        raise ValueError("Require a >= 0, m >= 6 and n >= max(3, a*binom(m,2))")
    rows = range(m)
    cap = 3 * a + 1
    total = cap * comb(m, 3)
    if n < c + 3:
        z = Counter({p: a - (p[1] < 3) for p in combinations(rows, 2)})
        z.update([(0,), (1,), (2,)])
        z.update([(0, 1, 2), (3, 4, 5)][:n-c])
        bonus = c + 3
    elif n > total:
        z = Counter({t: cap for t in combinations(rows, 3)})
        z[(0, 1, 2, 3)] = n - total
        bonus = total - n
    else:
        bonus = min(n, c + m // 2, (total - n) // (m - 3))
        match = ((i, i+1) for i in range(0, m-1, 2))
        z = Counter(islice(match, bonus))
        left = bonus - sum(z.values())
        for p in combinations(rows, 2):
            if not left:
                break
            z[p] += min(a, left)
            left -= min(a, left)
        left = n - bonus
        for t in combinations(rows, 3):
            if not left:
                break
            slots = cap - sum(z[p] for p in combinations(t, 2))
            z[t] = min(slots, left)
            left -= z[t]
    return +z, (m - 3) * n + bonus


def check(m, n, a):
    z, predicted = make(m, n, a)
    supports = [(set(range(m)).difference(e), count) for e, count in z.items()]
    if sum(z.values()) != n or sum(len(s)*k for s, k in supports) != predicted:
        raise ArithmeticError("wrong size or weight")
    for r in combinations(range(m), m-3):
        if sum(k for s, k in supports if s.issuperset(r)) >= 3*a+2:
            raise ArithmeticError(f"forbidden rectangle on rows {r}")
    return z, predicted


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("m", type=int)
    parser.add_argument("n", type=int)
    parser.add_argument("a", type=int)
    parser.add_argument("--through", type=int, help="check all widths through this value")
    args = parser.parse_args()
    if args.through is None:
        zeros, weight = check(args.m, args.n, args.a)
        print(f"{args.m} x {args.n}, {weight} ones")
        for i in range(args.m):
            print("".join(("0" if i in e else "1") * k for e, k in zeros.items()))
    else:
        if args.through < args.n:
            parser.error("--through must be at least n")
        for n in range(args.n, args.through+1):
            check(args.m, n, args.a)
        print(f"Verified {args.through-args.n+1} constructions")
