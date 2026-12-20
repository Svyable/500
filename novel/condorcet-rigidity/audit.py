"""Independent ordered-ballot evaluation of all 56 triples in each test."""
from itertools import combinations, permutations, product
from random import Random
rng = Random(1908)
A = range(3)
B = range(3, 8)
pairs = list(combinations(B, 2))
ballots = list(permutations(A, 2)) + list(permutations(B, 2))
tests = []
for s in combinations(range(8), 3):
    tests.append([[e for e in ballots if e[0] in s or (e[0] != c and e[1] in s)]
                  for c in range(8) if c not in s])
def check(g, tri, splits):
    x = dict(zip(permutations(A,2), tri))
    for (i,j), k in zip(pairs, splits):
        x[i,j], x[j,i] = k, g-k
    optimum = max(min(sum(x[e] for e in row) for row in block) for block in tests)
    delta = 19*optimum - 10*sum(x.values())
    k = 3*g
    cycle = tri in [(k,0,0,k,k,0), (0,k,k,0,0,k)]
    if delta < 0 or (delta == 0) != cycle:
        raise ValueError((g,tri,splits,delta))
    return int(delta == 0)
tight = count = 0
for bits in product(range(2), repeat=10):
    for t in [(3,0,0,3,3,0),(0,3,3,0,0,3),(2,1,0,3,3,0),(3,0,0,2,3,0)]:
        tight += check(1,t,bits)
        count += 1
for _ in range(1500):
    g = rng.randrange(30)
    t = tuple(rng.randrange(3*g+1) for _ in range(6))
    tight += check(g,t,[rng.randrange(g+1) for _ in pairs])
    count += 1
print(count, "profiles passed,", tight, "tight")
