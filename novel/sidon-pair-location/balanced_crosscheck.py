"""Independent exact enumeration; no assertion disabled under python -O."""
from itertools import combinations
from collections import Counter

def require(b, data):
    if not b: raise RuntimeError(data)

counts=Counter()
for k in range(1,7):
    for A in combinations(range(13),k):
        if len({a+b for i,a in enumerate(A) for b in A[i:]}) != k*(k+1)//2:
            continue
        for x in range(14):
            if x in A: continue
            C=[(a,b,c) for a in A for j,b in enumerate(A) for c in A[j:] if x+a==b+c]
            counts['candidate']+=1
            no_mean=not any(sum(B)==len(B)*x for r in range(1,k+1) for B in combinations(A,r))
            if no_mean: counts['no_mean']+=1
            near=k>=2 and A[-2]<x<A[-1] and 2*x>A[-1]+A[-2]
            if near:
                counts['near_top']+=1
                require(no_mean,(A,x,"near top"))
            for m in range(1,len(C)+1):
                for L in combinations(C,m):
                    counts['residual']+=1
                    adj=lambda p,q:p!=q and bool(set(p)&set(q))
                    if any(sum(adj(p,q) for q in L)<=1 for p in L): continue
                    counts['nonleaf']+=1
                    pred=[];supp=[]
                    for p in L:
                        pp=next(q for q in L if q!=p and q[0] in p[1:])
                        pred.append(pp)
                        supp.append(p[2] if p[1]==pp[0] else p[1])
                    require(len(set(pred))==m and set(pred)==set(L),(A,x,L,pred))
                    require(len(set(supp))==m and sum(supp)==m*x and set(supp)<=set(A),(A,x,L,supp))
                    require(not no_mean and not near,(A,x,L))
require(counts==Counter(candidate=7093,residual=6954,no_mean=5531,near_top=650,nonleaf=26),counts)
print("PASS",dict(counts))
