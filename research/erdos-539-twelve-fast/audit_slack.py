"""Exhaustively compare near-full scalar budgets and fast predicates.
The Lean implication remains the authority for certificate reuse."""
from itertools import combinations_with_replacement, product
from collections import Counter
from time import perf_counter

def dkey(d,a,b):
    z=0
    for i in range(d):
        z+=9**i*max(a%9-b%9,0)
        a//=9;b//=9
    return z
def low(n):
    return 9 if n>=11 else 8 if n>=9 else {8:7,7:6,6:5}.get(n,n)
def alloc(keys,b):
    if not keys:
        yield {}
        return
    k,*rest=keys
    for w in range(1,b-len(rest)+1):
        for A in alloc(rest,b-w):
            yield {k:w,**A}
def old(d,R):
    c=Counter(R);pairs=[(a,b,dkey(d,a,b),dkey(d,b,a)) for a in c for b in c if a!=b]
    K=sorted({0}|{s for _,_,a,b in pairs for s in (a,b)})
    return any(all(low(v)<=A[0] for v in c.values()) and
               all(c[a]+c[b]-1<=A[x]*A[y] for a,b,x,y in pairs)
               for A in alloc(K,9))
def fast(d,R):
    c=Counter(R);pairs=[(a,b,dkey(d,a,b),dkey(d,b,a)) for a in c for b in c if a!=b]
    K={0}|{s for _,_,a,b in pairs for s in (a,b)}
    if len(K)<8:return old(d,R)
    if all(v<=1 for v in c.values()):return True
    return (len(K)==8 and all(low(v)<=2 for v in c.values()) and
            all(c[a]+c[b]-1<=(2 if x==0 else 1)*(2 if y==0 else 1) for a,b,x,y in pairs))
rows=[]
for d,points in [(1,list(range(9))),(2,[9*x+y for x,y in product(range(3),repeat=2)])]:
    for n in range(1,10):
        for R in combinations_with_replacement(points,n):
            K={dkey(d,a,b) for a,b in product(set(R),repeat=2)}
            if 8<=len(K)<=9:rows.append((d,R))
t=perf_counter();O=[old(d,R) for d,R in rows];t1=perf_counter()-t
t=perf_counter();F=[fast(d,R) for d,R in rows];t2=perf_counter()-t
if O!=F:raise RuntimeError("fast filter mismatch")
print(f"{len(rows)} exact near-full budget controls, old={t1:.3f}s, new={t2:.3f}s")
# Mutant: three repeated zero rows at exactly eight occupied buckets.
R=(0,0,0,1,2,3,4,5,6,7)
if old(1,R) or fast(1,R):raise RuntimeError("duplicate mutant accepted")
print("Mutant duplicate rejected")
