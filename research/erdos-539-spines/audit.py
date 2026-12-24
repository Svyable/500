"""Exact finite controls for path packing, cross budgets and thresholds."""
from itertools import product, combinations
from collections import Counter

def require(test, why):
    if not test:
        raise RuntimeError(why)

def shadow(F):
    return {tuple(max(a-b,0) for a,b in zip(x,y)) for x,y in product(F,repeat=2)}

grid=list(product(range(3),repeat=2))
paths=thin=cross=0
for mask in range(1,1<<len(grid)):
    F=[x for j,x in enumerate(grid) if mask>>j&1]
    D=shadow(F)
    for i in (0,1):
        b=Counter(d[i] for d in D)
        f=Counter(x[i] for x in F)
        L=sorted(f)
        heavy=[a for a in L if 2*f[a]>b[0] and f[a]>=2]
        longest={}
        for a in heavy:
            longest[a]=1+max((longest[t] for t in heavy if t<a and b[a-t]==1),default=0)
            require(longest[a]+1<=b[0],("path",F,i,a,longest[a],b))
            paths+=1
        if len(L)>=2 and b[0]>=3 and b[0]%2==1 and all(v==1 for k,v in b.items() if k):
            c=(b[0]-1)//2
            require(len(F)<=c*len(L)+2*c,("thin",F,i,b))
            thin+=1
        for a,t in combinations(L,2):
            require(f[a]+f[t]-1<=b[max(a-t,0)]*b[max(t-a,0)],("cross",F,i,a,t))
            cross+=1

qtests=0
for Q in range(1,12):
    for a,b,t in product(range(1,Q+1),range(1,Q+1),range(1,Q*Q+1)):
        require((a*b>=t)==all(a>=k+1 or b>=(t+k-1)//k for k in range(1,Q+1)), "threshold")
        qtests+=1

# Attaining the r+1 path budget: one two-point fibre.
F=[(0,0),(0,1)]
D=shadow(F)
require(len(D)==2 and all(x[0]==0 for x in D), "sharp one-fibre control")
print(f"paths={paths}, thin={thin}, cross={cross}, threshold={qtests}; false r+2 rejected")
