"""Finite part of the 44 upper bound. Python 3.10+, no dependencies.
The state space and the transfer to trifference are described in Global.md.
This computation is outside the Lean proof of the interval [44,46].
"""
from functools import lru_cache
from itertools import combinations, combinations_with_replacement, permutations


def shapes(d, m):
    """All d by (10-d) binary matrices with m ones up to both axis orders."""
    n = 10 - d
    # Columns are subsets of d indices. Sorting them removes their order.
    # Discard a matrix only if a permutation of its d indices was seen.
    images = [
        [sum(1 << p[i] for i in range(d) if mask >> i & 1)
         for mask in range(1 << d)]
        for p in permutations(range(d))
    ]
    seen = set()
    for cols in combinations_with_replacement(range(1 << d), n):
        if sum(c.bit_count() for c in cols) != m or cols in seen:
            continue
        for image in images:
            seen.add(tuple(sorted(image[c] for c in cols)))
        yield cols


def outside(d, cols):
    """Max unused colors summed over nine induced matchings, or -1 if infeasible."""
    edges = [(i, j) for j, col in enumerate(cols) for i in range(d) if col >> i & 1]
    m = len(edges)
    groups = [[] for _ in edges]
    for size in range(1, min(d, len(cols)) + 1):
        for part in combinations(range(m), size):
            # Cross cells must be empty. The same test forbids a shared endpoint.
            if any((cols[edges[x][1]] >> edges[y][0]) & 1
                   for x in part for y in part if x != y):
                continue
            indices = sum(1 << edges[x][0] for x in part)
            free = sum(not (col & indices) for col in cols)
            mask = sum(1 << x for x in part)
            for x in part:
                groups[x].append((mask, free))

    @lru_cache(None)
    def solve(left, slots):
        if not left:
            return slots * len(cols)
        if not slots:
            return -1
        x = (left & -left).bit_length() - 1
        best = -1
        for mask, free in groups[x]:
            if mask & left == mask:
                tail = solve(left ^ mask, slots - 1)
                if tail >= 0:
                    best = max(best, free + tail)
        return best

    return solve((1 << m) - 1, 9)


def main():
    # Transposing preserves induced matchings. Only infeasibility is used
    # after transposition. The free-color score is directional.
    for d, m, expected in [(2, 15, -1), (3, 16, -1), (4, 17, -1), (5, 18, 0),
                           (5, 17, 5), (4, 16, 8)]:
        scores = [outside(d, cols) for cols in shapes(d, m)]
        result = max(scores)
        print(f"d={d} m={m} shapes={len(scores)} maximum={result}")
        if result != expected:
            raise ValueError((d, m, result, expected))


if __name__ == "__main__":
    main()
