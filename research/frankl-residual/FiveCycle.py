"""Exact union closure and all marginal counts for a five-rotation construction.
Run with Python 3.11+ without -O. No external packages.
"""
from collections import Counter
from itertools import product
from fractions import Fraction
from math import prod

source = {0,9,13,6,14,15}
F = {t: {x for x in source if x & 3 == t} for t in range(4)}
seed = (0,1,2,2,1)
G = [seed[i:]+seed[:i] for i in range(5)]
def join(a,b):
    return tuple(x|y for x,y in zip(a,b,strict=True))
def freq(rows,k):
    return tuple(sum(x>>i & 1 for x in rows) for i in range(k))
assert freq(source,4)==(3,3,4,4)
for s,t in product(F,repeat=2):
    assert {x|y for x in F[s] for y in F[t]}==F[s|t]
patterns=set()
for g in G:
    patterns |= {g}|{join(g,p) for p in patterns}
assert all(join(a,b) in patterns for a,b in product(patterns,repeat=2))
print('trace patterns by number of free blocks',sorted(Counter(sum(x in (1,2) for x in p) for p in patterns).items()))
def audit(r):
    rows=set()
    # Trace boxes are disjoint. Each coordinate is an independent 4-bit row.
    for p in patterns:
        alphabet=[F[t] for t in p*r]
        before=len(rows)
        for w in product(*alphabet):
            rows.add(sum(x<<(4*i) for i,x in enumerate(w)))
        assert len(rows)-before==prod(map(len,alphabet))
    # Each word belongs to a valid trace box. Since the boxes are complete,
    # closure follows from the two exhaustive join tests above.
    for row in rows:
        letters=tuple((row>>(4*i))&15 for i in range(5*r))
        trace=tuple(x&3 for x in letters)
        assert all(x in source for x in letters)
        assert trace[:5] in patterns and trace==trace[:5]*r
    counts=freq(rows,20*r)
    assert counts==counts[:4]*(5*r)
    print('r, rows, points, counts per block',r,len(rows),20*r,counts[:4])
    print('maximum frequency',Fraction(max(counts),len(rows)))
    return all(6*v < len(rows)*[3,3,4,4][i%4] for i,v in enumerate(counts))
assert not audit(1)
assert not audit(2)
assert audit(3)

# Check the coefficients for arbitrary replication, not just the first three values.
for j in range(5):
    for i in range(4):
        coeff=[sum(Fraction(sum(x>>i&1 for x in F[p[j]]),len(F[p[j]])) for p in patterns
                   if sum(t in (1,2) for t in p)==k) for k in range(6)]
        if i < 2:
            assert coeff==[1,9,0,7,2,0]
        else:
            assert [2*c for c in coeff]==[2,19,0,17,6,0]
assert Counter(sum(x in (1,2) for x in p) for p in patterns)=={0:1,1:10,3:10,4:5}
print('all polynomial coefficients checked')
