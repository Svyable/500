"""Emit the 30 representatives and their multiplicities in translation classes."""
from itertools import product, combinations
from collections import Counter

groups = ((0,4,8,9),(1,5),(2,6,10),(3,7))
H = [tuple(x%3 for x in (a,a+b,a-b,b,a,a+b,a-b,b,a,a,a-b))
     for b in range(3) for a in range(3)]
def sub(x,y):
    return tuple((a-b)%3 for a,b in zip(x,y))
def key(w):
    return min(tuple(tuple(sorted((s*w[i]+h[i])%3 for i in g)) for g in groups)
               for h in H for s in (1,-1))
def good(w):
    return all(any(a!=b and a!=c and b!=c for a,b,c in zip(x,y,w))
               for x,y in combinations(H,2))

# First and fourth coordinates form an information set for H.
counts = Counter()
for z in product(range(3), repeat=9):
    w = (0,*z[:2],0,*z[2:])
    if good(w):
        counts[key(w)] += 1
assert len(counts)==30 and sum(counts.values())==5712
for rep,n in sorted(counts.items()):
    w = [0]*11
    for g,t in zip(groups,rep):
        for i,x in zip(g,t):
            w[i]=x
    assert good(w)
    print(''.join(map(str,w)),n)
