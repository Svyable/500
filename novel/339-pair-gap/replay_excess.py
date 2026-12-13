"""Exact integer verification for shifted families determined by seven vertices."""

from itertools import product
from math import comb, prod


def check(test):
    if not test:
        raise ArithmeticError("seven-coordinate excess certificate failed")


# High bit first, so adding a bit or moving a bit left increases the mask.
FULL = 127
MASKS = range(FULL, -1, -1)
REQ = []
for u in MASKS:
    above = [u | (1 << j) for j in range(7) if not (u >> j & 1)]
    above += [u + (1 << j) for j in range(6) if (u >> j) & 3 == 1]
    check(all(v > u for v in above))
    REQ.append(sum(1 << v for v in above))


def ideals(j=0, family=0):
    if j == 128:
        yield family
        return
    yield from ideals(j + 1, family)
    if REQ[j] & family == REQ[j]:
        yield from ideals(j + 1, family | (1 << (127 - j)))


# Complementary trace pairs. When both traces are empty, the two
# corresponding tail edges are still distinct and disjoint.
PAIRS = {u: [(1 << v, 1 << (FULL ^ u ^ v)) for v in MASKS
             if not u & v and v <= (FULL ^ u ^ v)] for u in MASKS}


def coefficients(family):
    # Coefficient j multiplies binom(3r-8, r-j).
    c = [0] * 9
    for u in MASKS:
        if family >> u & 1:
            h = u.bit_count()
            c[h] += 1
            if not any(family & a and family & b for a, b in PAIRS[u]):
                c[h + 1] += 2
    return tuple(c)


def cap(r):
    return 2 * comb(3*r - 1, r - 1) + comb(3*r - 3, r - 2)


def weight(r, j):
    return comb(3*r - 8, r - j) if j <= r else 0


def polynomial(r, j):
    return prod(range(r-j+1, r+1)) * prod(range(2*r-7+j, 2*r+1))


def dot(a, b):
    return sum(x * y for x, y in zip(a, b))


def main():
    star = sum(1 << u for u in MASKS if u & 96)
    goal = coefficients(star)
    points = [[polynomial(r, j) for j in range(9)] for r in range(7, 16)]
    for r, row in enumerate(points, 7):
        check(sum(goal[j] * weight(r, j) for j in range(9)) == cap(r))
        for j in range(9):
            check(row[j] * weight(r, 0) == row[0] * weight(r, j))
    allowed = {r: sum(1 << u for u in MASKS if u.bit_count() <= r) for r in range(4, 7)}
    small = {r: set() for r in allowed}
    seen = set()
    ties = count = 0
    for family in ideals():
        count += 1
        for r in allowed:
            small[r].add(family & allowed[r])
        c = coefficients(family)
        ties += c == goal
        if c in seen:
            continue
        seen.add(c)
        gap = [x-y for x, y in zip(goal, c)]
        values = [dot(gap, row) for row in points]
        while values:
            check(values[0] >= 0)
            values = [b-a for a, b in zip(values, values[1:])]
    check(count == 44315)
    print("Trace families, distinct polynomials, identical to two-star", count, len(seen), ties)
    for r, families in small.items():
        weights = [weight(r, j) for j in range(9)]
        peak = max(dot(coefficients(f), weights) for f in families)
        check(peak == cap(r))
        print("Rank, realizable trace filters, sharp maximum", r, len(families), peak)


if __name__ == "__main__":
    main()
