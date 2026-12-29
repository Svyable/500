"""Exact adaptive full-fibre counts. No expanded product rows after the warm start."""
from itertools import permutations, combinations, product
from collections import Counter
from math import prod
from fractions import Fraction
source=[0,9,13,6,14,15]
def closure(seed):
    out=set()
    for j in range(5):
        a=seed[j:]+seed[:j]
        out|={a}|{tuple(x|y for x,y in zip(a,b)) for b in out}
    assert all(tuple(x|y for x,y in zip(a,b)) in out for a,b in product(out,repeat=2))
    return out
def trace(x,i,j):return (x>>i&1)+2*(x>>j&1)
def hist(rows):return sorted(Counter(tuple(w.count(i) for i in range(4)) for w in rows).items())
shapes={}
for s in sorted(set(permutations((0,1,1,2,2)))):
    B=closure(s)
    assert all(Counter((w[j],tuple(w.count(i) for i in range(4))) for w in B)==
               Counter((w[0],tuple(w.count(i) for i in range(4))) for w in B) for j in range(5))
    # Symbolic coefficients indexed by the powers of a,b,d.
    N,H=Counter(),Counter()
    for w in B:
        ex=(w.count(0),w.count(1)+w.count(2),w.count(3))
        N[ex]+=1
        H[ex]+=w[0]&1
    if len(B)==26:
        assert N=={(1,4,0):5,(0,3,2):10,(0,1,4):10,(0,0,5):1}
        assert H=={(1,4,0):2,(0,3,2):7,(0,1,4):9,(0,0,5):1}
    else:
        assert N=={(1,4,0):5,(0,4,1):5,(0,2,3):5,(0,0,5):1}
        assert H=={(1,4,0):2,(0,4,1):3,(0,2,3):4,(0,0,5):1}
    shapes[len(B)]=B
    assert all(sum(bool(w[0]&2) and (w.count(0),w.count(1)+w.count(2),w.count(3))==ex for w in B)==H[ex] for ex in N)
assert len(shapes)==2
F={t:[x for x in source if x&3==t] for t in range(4)}
warm=[sum(x<<(4*k) for k,x in enumerate(w)) for p in shapes[26] for w in product(*(F[t] for t in p*3))]
assert len(warm)==len(set(warm))==25681
def winners(rows,n):
    h=[sum(x>>i&1 for x in rows) for i in range(n)]
    return max(h),[i for i,v in enumerate(h) if v==max(h)]
v,I=winners(warm,60)
D=Counter(sum(x>>i&x>>j&1 for x in warm) for i,j in combinations(I,2))
assert v==16717 and D=={10953:180,11977:90,8777:90,11849:45,14283:30}
print('warm ties',len(I),'pair overlaps',D)

# A state records every point count conditional on the current pair.
# Keep the same local pair only if its copies remain global maximizers.
def start(rows,n,i,j):
    parts=[[x for x in rows if trace(x,i,j)==t] for t in range(4)]
    return list(map(len,parts)),[[sum(x>>k&1 for x in P) for P in parts] for k in range(n)]
def step(state,s,r):
    N,C=state
    assert N[1]==N[2] and max(map(sum,C))==N[1]+N[3]
    new=[0]*4
    out=[[0]*4 for _ in range(len(C)*5*r)]
    for p in shapes[s]:
        w=p*r
        mass=prod(N[t] for t in w)
        if not mass:continue
        new[w[0]]+=mass
        for j,t in enumerate(w):
            for i,c in enumerate(C):
                out[j*len(C)+i][w[0]]+=c[t]*(mass//N[t])
    return new,out
def evolve(rows,n,i,j,rounds):
    state=start(rows,n,i,j)
    for k in range(rounds):
        s,r=min(product(shapes,[1,2]),key=lambda z:Fraction(max(map(sum,(a:=step(state,*z))[1])),sum(a[0])))
        state=step(state,s,r)
        N,C=state
        best=max(map(sum,C))
        ids=[m for m,c in enumerate(C) if sum(c)==best]
        print(k+1,s,r,len(C),len(ids),round(best/sum(N),9))
        assert 3*best>=2*sum(N)
        if i not in ids or j not in ids:break
evolve(source,4,2,3,4)
for d in sorted(D):
    i,j=next((i,j) for i,j in combinations(I,2) if sum(x>>i&x>>j&1 for x in warm)==d)
    print('warm',d)
    evolve(warm,60,i,j,2)
