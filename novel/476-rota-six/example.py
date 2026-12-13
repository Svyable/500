"""Exact replay of the one-swap example over the field with 11 elements.

Run with Python 3.10 or later. All indices are zero based.
The incidence data below are 36 vectors. Each group of six is one row.
"""
from itertools import product

P = 11
R = range(6)
F = range(4)
rows = [
    [(0, 0, 7, 7, 4, 7), (0, 0, 5, 5, 7, 3), (0, 0, 1, 0, 4, 4), (9, 10, 0, 0, 7, 8), (1, 1, 0, 0, 8, 4), (2, 6, 0, 0, 0, 3)],
    [(0, 0, 5, 3, 8, 10), (0, 0, 1, 5, 6, 1), (0, 0, 1, 9, 7, 1), (4, 4, 0, 0, 6, 2), (6, 3, 0, 0, 2, 1), (8, 2, 0, 0, 2, 8)],
    [(0, 0, 7, 0, 4, 3), (0, 0, 3, 1, 8, 3), (0, 0, 4, 9, 4, 8), (7, 2, 0, 0, 0, 1), (1, 6, 0, 0, 2, 5), (9, 6, 0, 0, 10, 5)],
    [(0, 0, 4, 5, 5, 9), (0, 0, 5, 8, 3, 10), (0, 0, 1, 8, 4, 6), (5, 10, 0, 0, 0, 6), (8, 6, 0, 0, 6, 2), (3, 3, 0, 0, 9, 5)],
    [(6, 0, 7, 0, 4, 0), (2, 0, 4, 0, 1, 0), (10, 0, 9, 0, 4, 0), (0, 8, 0, 8, 0, 0), (0, 5, 0, 7, 0, 8), (0, 7, 0, 6, 0, 6)],
    [(6, 0, 0, 10, 7, 0), (1, 0, 0, 10, 5, 0), (8, 0, 0, 6, 4, 0), (0, 3, 8, 0, 0, 0), (0, 3, 3, 0, 0, 4), (0, 2, 6, 0, 0, 7)],
]


def rank(vectors):
    """Gaussian elimination in F_11."""
    basis = {}
    for row in vectors:
        v = list(row)
        for i in R:
            t = v[i] % P
            if not t:
                continue
            if i not in basis:
                inv = pow(t, -1, P)
                basis[i] = [inv * a % P for a in v]
                break
            v = [(a - t * b) % P for a, b in zip(v, basis[i])]
    return len(basis)


def board(prefix):
    return [[rank(prefix + [x, y]) == 6 for y in rows[5]] for x in rows[4]]


def solve(boards):
    """Exhaustive search with a prefix pruned only on a failed edge."""
    def extend(xs, ys):
        j = len(xs)
        if j == 6:
            return xs, ys
        for x in R:
            if x in xs:
                continue
            for y in R:
                if y not in ys and boards[j][x][y]:
                    result = extend(xs + [x], ys + [y])
                    if result is not None:
                        return result
        return None

    return extend([], [])


def test():
    assert len(rows) == 6 and all(len(row) == 6 and rank(row) == 6 for row in rows)
    assert len(set(v for row in rows for v in row)) == 36
    prefixes = [[rows[r][j] for r in F] for j in R]
    start = [board(prefix) for prefix in prefixes]
    for j, x, y in product(R, repeat=3):
        # The first three columns require different halves, the last three equal halves.
        assert start[j][x][y] == (((x < 3) != (y < 3)) == (j < 3))
    assert solve(start) is None
    print("Six input bases. Identity prefix has the odd obstruction and no completion.")
    wins = 0
    for r, k in product(F, range(1, 6)):
        moved = [p.copy() for p in prefixes]
        moved[0][r], moved[k][r] = moved[k][r], moved[0][r]
        # Check Nearby at pivot 0 directly, including the partner test.
        assert all(rank(moved[0] + [y]) == 5 for y in rows[5])
        live = [u for u in R if rank(moved[k] + [rows[4][u]]) == 5]
        assert len(live) >= 4
        boards = [board(p) for p in moved]
        sol = solve(boards)
        if sol is not None:
            wins += 1
            p, q = sol
            assert sorted(p) == sorted(q) == list(R)
            assert all(rank(moved[j] + [rows[4][p[j]], rows[5][q[j]]]) == 6 for j in R)
        if (r, k) == (2, 3):
            assert len(live) == 4 and sol is not None
            assert sum(map(any, boards[k])) == 4  # Two empty rows rule out Blocks.
            print("Row 2, columns 0 and 3. Live X entries at partner", live)
            print("Finishing permutations", sol)
    assert wins == 12
    print("All 20 swaps meet Nearby. Exactly 12 have a completion.")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O to enable the assertions")
    test()
