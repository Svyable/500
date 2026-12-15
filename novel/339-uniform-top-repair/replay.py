# SPDX-License-Identifier: Apache-2.0
from math import comb
from itertools import combinations

def check(p,msg):
    if not p: raise AssertionError(msg)

def masks(m,k):
    return [sum(1<<i for i in S) for S in combinations(range(m),k)]

cases=0
for k in range(1,5):
    for q in range(2,k+3):
        for m in range(2*k-1,min((q+1)*k,13)):
            L=masks(m,k); T=masks(m,k-1)
            d=comb(m-k+1,k); D=q*comb(m-k,k-1)
            check(0<d<=D,(m,k,q))
            check(all(sum(not (s&t) for t in T)*q==D for s in L),(m,k,q,"left"))
            check(all(sum(not (s&t) for s in L)==d for t in T),(m,k,q,"right"))
            # Verify the matching independently by augmenting paths.
            owner={}
            def aug(s,seen):
                for t in T:
                    if s&t: continue
                    for j in range(q):
                        p=(t,j)
                        if p in seen: continue
                        seen.add(p)
                        if p not in owner or aug(owner[p],seen):
                            owner[p]=s
                            return True
                return False
            for s in L:
                check(aug(s,set()),(m,k,q,s))
            check(len(owner)==len(L)==comb(m,k),(m,k,q,"count"))
            cases+=1
print(f"{cases} exact tagged-degree and matching replays PASS")
check(2*comb(14,7)==6864,"rank eight")
check(comb(21,7)>2*comb(21,6),"beyond two-tag threshold")
