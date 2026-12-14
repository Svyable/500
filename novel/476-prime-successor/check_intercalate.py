"""Independent integer controls for Swap.md. Python standard library only."""
from collections import Counter
from itertools import permutations, combinations
from math import comb, factorial, prod


def sign(row):
    return (-1)**sum(x > y for x, y in combinations(row, 2))


def check(test, label):
    if not test:
        raise AssertionError(label)


def enumerate_order(n, expected):
    identity = tuple(range(n))
    signs = {p: sign(p) for p in permutations(identity)}
    options = [[(p, sum(1 << (i*n+x) for i, x in enumerate(p)))
                for p in signs if p[0] == j] for j in identity]
    mass = Counter()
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
    print(f"PASS n={n} reduced={reduced} M={m} A={a} signed={signed} moment={moment}")


if __name__ == "__main__":
    enumerate_order(4, 4)
    enumerate_order(6, 9408)
