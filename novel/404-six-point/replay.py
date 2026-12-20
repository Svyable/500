"""Check all pair witnesses, including the least-period condition, without Lean."""
from itertools import combinations
from collections import Counter

N = 30030
primes = (2, 3, 5, 7, 11, 13)


def lift(n, i, j):
    return 6*n + 15015*i + 20020*j


def tile(a, b):
    return {lift(a*(i == 0) + b*(j == 0), i, j)
            for i in range(2) for j in range(3)}


def labels(n):
    x, y, z, w = (n % p == 0 for p in primes[2:])
    return [(int(w and y), int(not w and x and z)),
            (int(z and y and w), int(not z and x)),
            (int(w), int(x and y and z))]


def check():
    tiles = [tile(1001, 715), tile(455, 0), tile(0, 385)]
    for a in tiles:
        if len(a) != 6 or len({i % 6 for i in a}) != 6:
            raise ValueError("bad tile")
        print(sorted(a))
    for k, pair in enumerate(combinations(tiles, 2)):
        c = {lift(n, *labels(n)[k]) % N for n in range(5005)}
        if len(c) != 5005:
            raise ValueError("bad complement size")
        covers = [Counter((i+j) % N for i in a for j in c) for a in tiles]
        if any((counts == Counter(range(N))) != (a in pair)
               for a, counts in zip(tiles, covers)):
            raise ValueError("wrong compatibility pattern")
        if any(all((i+N//p) % N in c for i in c) for p in primes):
            raise ValueError("short period")
        print('pair', k, 'covers each residue once per tile, minimum period', N)


if __name__ == '__main__':
    check()
