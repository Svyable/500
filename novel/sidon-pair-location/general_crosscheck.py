from itertools import combinations_with_replacement
from functools import lru_cache
def sidon(A):
    z=[a+b for a,b in combinations_with_replacement(sorted(A),2)]
    return len(z)==len(set(z))
def cert(A,x):
    return tuple((a,b,c) for a in sorted(A) for b,c in combinations_with_replacement(sorted(A),2) if x+a==b+c)
def require(ok,msg):
    if not ok:raise AssertionError(msg)
def neigh(L,p): return [q for q in L if p!=q and set(p)&set(q)]
def residual(L,v): return tuple(p for p in L if v not in p)
@lru_cache(None)
def brute(L):
    return 0 if not L else 1+min(brute(residual(L,v)) for v in set(L[0]))
@lru_cache(None)
def solve(L):
    if not L:return 0
    p=min(L,key=lambda p:len(neigh(L,p)))
    qs=neigh(L,p)
    if not qs:return 1+solve(residual(L,p[0]))
    if len(qs)==1:return 1+solve(residual(L,min(set(p)&set(qs[0]))))
    require(all(len(neigh(L,q))==2 for q in L),"leafless degree two")
    v,w=(min(set(p)&set(q)) for q in qs)
    for z in (v,w):
        R=residual(L,z)
        require(len(R)==len(L)-2 and any(len(neigh(R,t))<=1 for t in R),"opening exposes leaf")
    return 1+min(solve(residual(L,v)),solve(residual(L,w)))
pairs=states=cores=repairs=midpoints=0
for mask in range(1<<12):
    A={i for i in range(12) if mask>>i&1}
    if not sidon(A):continue
    for x in set(range(12))-A:
        L=cert(A,x)
        for m in range(1<<len(L)):
            R=tuple(p for i,p in enumerate(L) if m>>i&1)
            if R and all(len(neigh(R,p))>=2 for p in R):cores+=1
            require(solve(R)==brute(R),"residual optimum")
            states+=1
        mids=[(b,c) for b,c in combinations_with_replacement(sorted(A),2) if b+c==2*x]
        require(len(mids)<=1,"midpoint uniqueness")
        if mids:
            midpoints+=1
            cost=1+min(solve(residual(L,v)) for v in mids[0])
        else:cost=solve(L)
        S=sorted(A);best=len(S)+1
        for d in range(1<<len(S)):
            D={v for i,v in enumerate(S) if d>>i&1}
            if sidon((A-D)|{x}):
                best=min(best,len(D));repairs+=1
        require(best==cost,"full optimum")
        pairs+=1
L=cert({0,2,3,7},4)
require(len(L)==3 and solve(L)==2 and all(len(neigh(L,p))==2 for p in L),"triangle cost")
print(f"PASS {pairs} candidates; {states} induced states; {cores} leafless cores; {midpoints} midpoint cases; {repairs} successful repairs")
