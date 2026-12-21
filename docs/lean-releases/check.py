from collections import Counter
from itertools import product
def collisions(c):
    return sum(v*(v-1) for v in c.values())
for a,b in [(3,4),(4,4)]:
    g=list(product(range(a),range(b)))
    valid=strict=tight=0
    for mask in range(1<<len(g)):
        s={p for i,p in enumerate(g) if mask>>i & 1}
        x=Counter(i for i,j in s)
        y=Counter(j for i,j in s)
        r=sum(v>1 for v in x.values())
        c=sum(v>1 for v in y.values())
        z=sum(x[i]>1 and y[j]>1 for i,j in s)
        assert len(s)+r+c<=a+b+z and z<=r*c
        if len(s)>=a+b: assert z>=len(s)-a-b+4
        if len({j-i for i,j in s})!=len(s): continue
        valid+=1
        h=set(g)-s
        cost=2*len(h)+collisions(Counter(j-i for i,j in h))
        lhs=collisions(Counter(i+j for i,j in s))
        assert lhs<=cost
        strict+=cost<min(a,b)*len(h)
        tight+=cost==lhs
    print(a,b,1<<len(g),valid,strict,tight)
# A one-hole example where the new inequality is sharp.
grid=set(product([0,1,3],[0,3,7]))
s=grid-{(0,0)}
assert len({j-i for i,j in s})==len(s)
assert collisions(Counter(i+j for i,j in s))==2
