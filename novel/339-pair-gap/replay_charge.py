"""Independent integer checks for the pivot count and the cycle obstruction."""

from itertools import combinations, permutations, product
from math import comb


def check(value):
    if not value:
        raise ArithmeticError("failed consistency check")


def boards():
    valid = 0
    high = [0, 0]
    for rows in product(range(16), repeat=3):
        if any(all(row >> j & 1 for row, j in zip(rows, cols))
               for cols in permutations(range(4), 3)):
            continue
        valid += 1
        w = sum(v.bit_count() for v in rows)
        hits = sum(bool(i & 4) and bool(j & 8) for i, j in permutations(rows, 2))
        check(w <= 6 + hits)
        if w > 6:
            check(0 in rows and w <= 8)
            high[w - 7] += 1
    print("Transversal-free boards, seven marks, eight marks", valid, *high)


def masks(items, k):
    return [sum(1 << j for j in c) for c in combinations(items, k)]


def example():
    # Vertices 0 through 7 carry the prefix test. Count every head pair.
    V = range(13)
    family = {e for e in masks(V, 4) if (e & 255).bit_count() >= 3}
    check(len(family) == 350 and comb(13, 4) - comb(11, 4) == 385)
    by_kind = {}
    for head in masks(V, 2):
        T = [i for i in V if not (head >> i & 1)]
        tail = [e for e in family if not (e & head)]
        singles = sum((e & head).bit_count() == 1 for e in family)
        g = comb(11, 2) - (len(family) - len(tail) - singles)
        d = 2 * comb(11, 3) - singles
        ordered = sum(not (e & f) for e in tail for f in tail)
        check(ordered >= comb(7, 4) * (len(tail) - d))
        check(ordered > comb(7, 4) * g)
        # Direct search for a rectangle and a simultaneous heavy pool.
        found = False
        for a in masks(T, 3):
            if (a & 255).bit_count() < 3:
                continue
            for pool in masks([i for i in T if not (a >> i & 1)], 5):
                pivots = [1 << i for i in T if pool >> i & 1 and
                          a | (1 << i) in family and pool ^ (1 << i) in family]
                for p, q in combinations(pivots, 2):
                    b = pool ^ p ^ q
                    if all(row | (1 << j) in family for row in (a, b)
                           for j in V if (head | p | q) >> j & 1):
                        found = True
                        break
                if found:
                    break
            if found:
                break
        check(found)
        key = (head & 255).bit_count()
        data = (len(tail), d, g, ordered, 35 * g)
        check(by_kind.setdefault(key, data) == data)
    print("Head hits mapped to tail size, single losses, double losses, pairs, 35G", by_kind)


def marked_graphs(m):
    # Enumerate loopless graphs row by row, pruning a forbidden two-step path.
    count = peak = 0
    rows = []

    def visit(i):
        nonlocal count, peak
        if i == m:
            count += 1
            peak = max(peak, sum(mask.bit_count() for mask in rows))
            return
        for out in range(1 << m):
            if out >> i & 1:
                continue
            if any(((out >> j & 1) and old & ~(1 << i)) or
                   ((old >> i & 1) and out & ~(1 << j))
                   for j, old in enumerate(rows)):
                continue
            rows.append(out)
            visit(i + 1)
            rows.pop()

    visit(0)
    check(peak == m * m // 4)
    check(m * (m - 1) + 2 * peak < 3 * (m * m // 2))
    print("Labels, admissible marked graphs, maximum", m, count, peak)


if __name__ == "__main__":
    boards()
    example()
    for m in range(3, 7):
        marked_graphs(m)
    for r in range(2, 101):
        n = 3 * r + 1
        check(comb(n, r) + 2 * comb(n - 1, r - 1) ==
              3 * (comb(n, r) - comb(n - 2, r)))
        check(comb(n - 2, r) == 2 * comb(n - 2, r - 1))
