"""Exhaustively replay every deletion in small cyclic examples, using CRT."""
from itertools import product
from math import prod, gcd


def check(a, b, *axes):
    mods = (a, b, *axes)
    P = prod(mods)
    assert len(axes) >= 4 and axes[0] % 2 and a >= 2 and b >= 3
    assert all(m > 1 and gcd(P // m, m) == 1 for m in mods)
    units = [P // m * pow(P // m, -1, m) for m in mods]

    def crt(*coords):
        return sum(u * v for u, v in zip(units, coords, strict=True)) % P

    tiles = []
    for h in range(len(axes) - 1):
        tile = set()
        for i, j in product(range(a), range(b)):
            s = [0] * len(axes)
            if h == 0:
                s[0], s[1] = i == 0, j == 0
            elif h == 1:
                s[2] = j == 0
            else:
                s[h + 1] = i == 0
            tile.add(crt(i, j, *s))
        assert len(tile) == a * b
        tiles.append(tile)

    for h in range(len(tiles)):
        C = set()
        for x, y, w, *z in product(*map(range, axes)):
            if h == 0:
                p, q = w == y == 0, x == 0 and not any(z)
            elif h == 1:
                p, q = w == y == 0, w != 0 and x == 0 and not any(z)
            else:
                t = z[h - 2]
                p = t == y == w == 0
                q = t != 0 and x == 0 and sum(z) == t
            C.add(crt(p, q, x, y, w, *z))
        assert len(C) * a * b == P
        for i, T in enumerate(tiles):
            assert (len({(c + t) % P for c in C for t in T}) == P) == (i != h)
        for d in range(2, P + 1):
            if P % d == 0:
                assert any((c + P // d) % P not in C for c in C)
    print(a * b, len(tiles), P, "OK")


if __name__ == "__main__":
    check(2, 5, 3, 7, 11, 13)
    check(3, 5, 7, 2, 11, 13)
    check(4, 3, 5, 7, 11, 13)
    check(2, 5, 3, 7, 11, 13, 17)
