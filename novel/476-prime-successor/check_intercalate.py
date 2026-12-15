"""Independent integer controls for Swap.md. Python standard library only."""
from collections import Counter
from itertools import permutations, combinations
from math import comb, factorial, prod


def sign(row):
    return (-1)**sum(x > y for x, y in combinations(row, 2))


def check(test, label):
    if not test:
        raise AssertionError(label)


def trade(rows, b, i, j, x, y, z):
    """Follow the unique alternating path starting in row b outside the block."""
    n = len(rows)
    patterns = {"I": (x, y, y, x), "Q": (x, y, y, z), "D": (y, x, z, y)}
    cells = [(0, i), (0, j), (b, i), (b, j)]
    block = tuple(rows[r][c] for r, c in cells)
    kind = next(k for k, v in patterns.items() if v == block)
    # Rows 0..n-1, columns n..2n-1.
    current, prev = b, None
    path = []
    while True:
        if current < n:
            r = current
            c = next(c for c in (rows[r].index(x), rows[r].index(z))
                     if c+n != prev and (r, c) not in cells)
            prev, current = r, c+n
        else:
            c = current-n
            r = next(r for r in range(n) if r != prev and rows[r][c] in (x, z)
                     and (r, c) not in cells)
            prev, current = c+n, r
        path.append((r, c))
        check(len(path) < 2*n, "cycle")
        if current in (0, n+i, n+j):
            break
    ends = {n+j: "IQ", n+i: "ID", 0: "QD"}[current]
    check(kind in ends, ("endpoint", kind, current))
    target = ends.replace(kind, "")
    edited = [list(row) for row in rows]
    flip = {x: z, z: x}
    for r, c in path:
        edited[r][c] = flip[edited[r][c]]
    if current == 0:
        edited = [[flip.get(v, v) for v in row] for row in edited]
    for (r, c), v in zip(cells, patterns[target]):
        edited[r][c] = v
    return tuple(map(tuple, edited)), ends


def marked_trades(rows, signs, weight, tested):
    n = len(rows)
    for b in range(1, n):
        for i, j in combinations(range(n), 2):
            if rows[0][j] == rows[b][i]:
                x, y = rows[0][i], rows[0][j]
                choices = (set(range(n)) - {x, y} if x == rows[b][j] else [rows[b][j]])
            elif rows[0][i] == rows[b][j]:
                x, y = rows[0][j], rows[0][i]
                choices = [rows[b][i]]
            else:
                continue
            for z in choices:
                out, case = trade(rows, b, i, j, x, y, z)
                # Failed Latin constraints would give a missing key.
                new = prod(signs[p] for p in out)*prod(signs[p] for p in zip(*out))
                check(new == (-weight if case == "QD" else weight), "trade sign")
                check(trade(out, b, i, j, x, y, z) == (tuple(rows), case), "inverse")
                tested[case] += 1


def enumerate_order(n, expected):
    identity = tuple(range(n))
    signs = {p: sign(p) for p in permutations(identity)}
    options = [[(p, sum(1 << (i*n+x) for i, x in enumerate(p)))
                for p in signs if p[0] == j] for j in identity]
    mass, trades = Counter(), Counter()
    reduced = signed = moment = 0

    def extend(rows, mask):
        nonlocal reduced, signed, moment
        if len(rows) < n:
            for row, bits in options[len(rows)]:
                if not mask & bits:
                    extend(rows+[row], mask | bits)
            return
        reduced += 1
        weight = prod(signs[p] for p in rows)*prod(signs[col] for col in zip(*rows))
        by_symbol = prod(signs[tuple(row.index(x) for row in rows)] for x in identity)
        check(weight == (-1)**comb(n, 2)*by_symbol, "coordinate swap")
        signed += weight
        marked_trades(rows, signs, weight, trades)
        # Enumerate all subsquares, independently of the marked cell test.
        moment += weight*sum(a[i] == b[j] and b[i] == a[j]
                             for a, b in combinations(rows, 2)
                             for i, j in combinations(identity, 2))
        # Any nonfirst row can occupy the second position. The sign is
        # unchanged by arbitrary row permutations in even order.
        for row in rows[1:]:
            mass[row] += weight*factorial(n-2)

    extend([identity], sum(1 << (i*n+i) for i in identity))
    check(reduced == expected, ("number of squares", n, reduced))
    check(moment == comb(n, 2)*signed, ("first moment", n, moment, signed))
    m = sum(c for p, c in mass.items() if p[0] == 1)
    a = sum(c for p, c in mass.items() if p[:2] == (1, 0))
    check(n*a == 2*m, ("swap", n, m, a))
    # Restore every first row via a global symbol permutation.
    block = Counter()
    for row, weight in mass.items():
        for alpha in signs:
            pattern = (alpha[0], alpha[1], alpha[row[0]], alpha[row[1]])
            block[pattern] += weight
    for x, y, z in permutations(identity, 3):
        inter = block[x, y, y, x]
        path = block[x, y, y, z]
        other = block[x, y, z, x]
        check(inter == path+other and path == other, ("local", x, y, z))
        check(inter == factorial(n-2)*a, ("normalization", x, y))
    print("PASS path switches", dict(trades))
    print(f"PASS n={n} reduced={reduced} M={m} A={a} signed={signed} moment={moment}")


if __name__ == "__main__":
    enumerate_order(4, 4)
    enumerate_order(6, 9408)
