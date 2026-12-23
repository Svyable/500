from itertools import product,combinations
from functools import lru_cache
n=11;q=8
profiles=[(2,5),(2,6),(3,4),(3,5),(4,3),(4,4),(4,5),(5,3),(5,4),(6,2),(6,3)]
def table(r,d):
    pairs=[(a,b) for a in range(r) for b in range(a) ]
    # ordered by interval length so shorter contained intervals assigned first
    pairs.sort(key=lambda ab:ab[0]-ab[1])
    t={}
    def rec(k):
        if k==len(pairs):
            if set(t.values())==set(range(1,d+1)):
                yield tuple(t.get((a,b),0) for a in range(r) for b in range(r))
            return
        a,b=pairs[k]
        lo=max(t.get((a-1,b),0),t.get((a,b+1),0))+1
        hi=d-(r-1-a+b)
        for x in range(lo,hi+1):
            t[a,b]=x
            yield from rec(k+1)
        t.pop((a,b),None)
    yield from rec(0)
def comps(n,r,b):
    if r==0:
        if n==0:yield ()
        return
    for x in range(1,min(b,n-r+1)+1):
        for s in comps(n-x,r-1,b):yield (x,)+s
patterns={}
for r,b in profiles:
    for s in comps(n,r,7 if b==6 else 6 if b==5 else b):
        for d in range(r-1,q-b+1):
            for t in table(r,d):
                need=[0]*(d+1)
                for a in range(r):
                    for c in range(a):
                        k=t[a*r+c]
                        need[k]=max(need[k],(s[a]+s[c]-2+b)//b)
                if sum(need)<=q-b:
                    patterns.setdefault((r,s,t),[]).append(b)
print('patterns',len(patterns))
from collections import Counter
print(Counter((r,tuple(sorted(s)),tuple(bs)) for (r,s,t),bs in patterns.items()))
# write patterns metadata
with open('patterns.txt','w') as f:
    print(len(patterns),file=f)
    for (r,s,t),bs in patterns.items():print(r,*s,*t,len(bs),*bs,file=f)
