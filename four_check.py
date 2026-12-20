"""Independent finite check of the four-tile example and forced translations."""
from itertools import product

M, P = 14, 210
U, V = (2, 7), (70, 42)


def tile(u, s):
    return {15*i + (s if i % u == 0 else 0) for i in range(M)}


def complement(a, b):
    def mark(x):
        if a == b:
            return a if x % 15 == 0 else 0
        return a * (x % 3 != 0) + b * (x % 5 != 0)
    return {x for x in range(P) if (x-mark(x)) % M == 0}


for u, s in product(U, V):
    assert {x % M for x in tile(u, s)} == set(range(M))

for a, b in product(U, repeat=2):
    C = complement(a, b)
    assert len(C) == 15
    assert all({(x+t) % P for x in C} != C for t in range(1, P))
    for A in (tile(a, 70), tile(b, 42)):
        assert sorted((x+y) % P for x in A for y in C) == list(range(P))

for s in V:
    # For x in any common complement, cover x+s+15 with the 7-tile.
    # A nonzero tile difference cannot be a complement difference.
    forbidden = {a-b for u in U for a in tile(u, s) for b in tile(u, s) if a != b}
    possible = {s+15-y for y in tile(7, s)} - forbidden
    assert possible == {s}
    assert 0 < s < P and P % s == 0

print("Passed 4 lattice tests, 4 least periods, 8 unique covers and 2 forced translations")
