"""Exact tests for the permutation construction. No logarithms or sampling."""
from itertools import combinations
from math import comb, factorial, prod
from collections import Counter
def check(rows, mask, r):
    assert all(x|y in rows for x in rows for y in rows)
    fibres = {a: frozenset(x for x in rows if x&mask==a) for a in {x&mask for x in rows}}
    slots = [fibres[x&mask] for x in rows]*r + [frozenset([0])]
    t=len(slots)
    # Each unordered s-subset appears s!(t-s)! times over all permutations.
    totals=[]
    for s in range(1,t+1):
        counts=Counter()
        for group in combinations(slots,s):
            u={0}
            for f in group: u={x|y for x in u for y in f}
            counts[len(u)]+=1
        assert sum(counts.values())==comb(t,s)
        totals.append((prod(n**e for n,e in counts.items()),comb(t,s)))
        print(s,dict(sorted(counts.items())))
    a,b=totals[0]
    assert all(x**b<a**y for x,y in totals[1:])
    print('all mixed products strictly smaller',t,'slots')
    return totals
if __name__=='__main__':
    six=[0,9,13,6,14,15]
    assert sum((x|y)&3!=3 for x in six for y in six)==17
    assert sum((x|y)&3 in (1,2) for x in six for y in six)==16
    # Completing just 00 with a 01 row raises the count from 16 to 17.
    assert sum(((x|y or 9)&3) in (1,2) for x in six for y in six)==17
    check(six,3,2)
    check([0,1,3],2,3)
