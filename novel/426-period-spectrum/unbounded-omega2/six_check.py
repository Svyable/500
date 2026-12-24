"""Independent finite checks of the six-point period construction."""
from itertools import product
from math import prod

qs = [7, 43]
Q = prod(qs)
tiles = {(j, a): tuple(Q*i + (6*Q//q if i % a == 0 else 0) for i in range(6))
         for j, q in enumerate(qs) for a in (2, 3)}
assert len(set(map(frozenset, tiles.values()))) == 4
for j, q in enumerate(qs):
    s = 6*Q//q
    forbidden = {x-y for a in (2, 3) for x in tiles[j,a] for y in tiles[j,a] if x != y}
    assert {s+Q-y for y in tiles[j,3]} - forbidden == {s}
for n in range(3):
    P = 6*prod(qs[:n])
    facets = set()
    for choice in product((2, 3), repeat=n):
        C = {x for x in range(P) if (x-sum(a for a,q in zip(choice,qs) if x % q)) % 6 == 0}
        assert all(any((x+d) % P not in C for x in C) for d in range(1,P) if P % d == 0)
        works = frozenset(i for i,T in tiles.items()
                          if sorted((x+y) % P for x in C for y in T) == list(range(P)))
        assert works == {i for i in tiles if i[0] >= n or choice[i[0]] == i[1]}
        facets.add(works)
    assert len(facets) == 2**n
    print(f'P={P}, {len(facets)} distinct maximal families')
