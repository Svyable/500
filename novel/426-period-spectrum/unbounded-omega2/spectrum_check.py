"""Small independent checks for the exact six-point period spectrum."""
from itertools import product
from math import gcd, prod


def check(qs, periods):
    Q = prod(qs)
    steps = [6*Q//q for q in qs]
    rail = [Q*i for i in range(6)]
    tiles = {(j,a): [x+(s if i % a == 0 else 0) for i,x in enumerate(rail)]
             for j,s in enumerate(steps) for a in (2,3)}
    count = 0
    for p in periods:
        assert p % 6 == 0 and 6*Q % p == 0
        for mask in product(range(4), repeat=len(qs)):
            if any(m == 3 and s % p for m,s in zip(mask,steps)):
                continue
            group = [3 if m & 2 else 2 for m in mask]
            def signal(x):
                return sum(a for a in (2,3) if any(
                    b == a and x % gcd(p,q) for q,b in zip(qs,group)))
            C = {x for x in range(p) if (x-signal(x)) % 6 == 0}
            assert len(C)*6 == p
            assert all(any((x+d)%p not in C for x in C)
                       for d in range(1,p) if p%d == 0)
            chosen = [T for (j,a),T in tiles.items() if mask[j] & (a-1)]
            for T in [rail]+chosen:
                assert len({(x+y)%p for x in T for y in C}) == p
            count += 1
    print(f'{qs}: checked {count} compatible period and family choices')


check([7,43], [6,42,258,1806])
# 1807 = 13*139. Activate only a proper factor of a composite coordinate.
check([7,43,1807], [78,834,546])

# Enumerate every complement mod 42 of the progression with step 7.
# Such a complement chooses one point from each residue class mod 7.
# Encode the two shifted tiles by their forbidden nonzero differences.
tiles = [[7*i+(6 if i%a == 0 else 0) for i in range(6)] for a in (2,3)]
forbidden = {(x-y)%42 for T in tiles for x in T for y in T if x != y}
survivors = set()
for digits in product(range(6), repeat=7):
    C = [i+7*d for i,d in enumerate(digits)]
    if all((x-y)%42 not in forbidden for x in C for y in C):
        survivors.add(tuple(sorted(C)))
assert survivors == {tuple(range(r,42,6)) for r in range(6)}
print('All 279936 progression complements tested. Exactly six survive both tiles.')
