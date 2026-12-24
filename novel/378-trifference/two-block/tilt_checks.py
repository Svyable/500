"""Independent integer-price and partition controls; checks survive python -O."""
from itertools import combinations
from math import comb

n = 0
faces = 0
for q in range(3, 101):
    Q = q + 1
    for r in range(2, q):
        d = Q-r
        if r*(r-1) < Q or d*(d+1) < Q:
            continue
        faces += 1
        for t in range(1, Q):
            lhs = r*(r-1)*(Q-t)+d*(d+1)*t-Q*t*(Q-t)
            if lhs != Q*(t-r)*(t-r+1) or lhs < 0:
                raise ValueError((q,r,t))
            n += 1
        for u,v in [(0,1),(1,0),(2,3),(17,5)]:
            m = u*comb(q,d-1)+v*comb(q,d)
            c = u*comb(q,r-1)+v*comb(q,r-2)
            N = u*r*comb(q,d-1)+v*(r-1)*comb(q,d)
            if Q*N != r*(r-1)*m+d*(d+1)*c:
                raise ValueError((q,r,u,v))
# Test the exact two-wallet cost against all allowable degree pairs.
for q in range(3,101):
    Q=q+1
    for r in range(3,q):
        d=Q-r
        if r*(r-1)<Q or d*(d+1)<Q:
            continue
        for x in range(1,Q):
            if x*max(0,2*r-1-x)>r*(r-1):
                raise ValueError("row")
            for y in range(1,Q-x+1):
                cost=max(0,2*d+1-y)+(y==1)
                if y*cost>d*(d+1) or max(0,2*r-1-x)+cost<Q+(y==1):
                    raise ValueError("col")
# Independently verify all triples for small Boolean layers.
triples = 0
for q in range(3,8):
    P=frozenset(range(q))
    for j in range(1,q-1):
        words=[]
        for A in combinations(P,j):
            A=frozenset(A)
            for i in P-A:
                words.append((A,P-A-{i},i))
        for x,y,z in combinations(words,3):
            if not any(len({x[k],y[k],z[k]})==3 for k in range(3)):
                raise ValueError((q,j,x,y,z))
            triples+=1
# One unit lower in either adjacent wallet destroys equality already q=5.
if 6*30 <= (3*2-1)*10+(3*4)*10:
    raise ValueError("mutated wallet failed to break")
print(f"{faces} faces; {n} scalar identities; {triples} exact triples; one-price mutant rejected")
