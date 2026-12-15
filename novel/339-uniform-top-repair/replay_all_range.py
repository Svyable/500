# SPDX-License-Identifier: Apache-2.0
from math import comb
from itertools import combinations

def check(b, msg):
    if not b: raise AssertionError(msg)

def masks(m,k):
    return [sum(1<<i for i in v) for v in combinations(range(m),k)]

cases=assignments=wide=0
for k in range(1,4):
    for q in range(1,k+3):
        for m in range(2*k-1,12):
            C=masks(m,k); T=masks(m,k-1)
            V=[(s,-1) for s in C]+[(t,z) for t in T for z in range(q)]
            a=len(C); b=q*len(T)
            adj=[[j for j,(t,w) in enumerate(V) if not(s&t) and (z<0 or w<0)]
                 for s,z in V]
            owner={}
            def aug(i,seen):
                for j in adj[i]:
                    if j in seen: continue
                    seen.add(j)
                    if j not in owner or aug(owner[j],seen):
                        owner[j]=i
                        return True
                return False
            got=sum(aug(i,set()) for i in range(len(V)))
            want=min(2*a,a+b)
            check(got==len(owner)==want,(m,k,q,got,want))
            # Explicit covers: either all common vertices, or a whole side.
            for i,row in enumerate(adj):
                for j in row:
                    check(i<a or j<a,"tag/tag conflict")
            cases+=1; assignments+=got; wide+=b<a
check(min(2*comb(21,7),comb(21,7)+2*comb(21,6))==224808,"strict transition")
print(f"{cases} graphs; {assignments} matched obligations; {wide} wide cases PASS")
