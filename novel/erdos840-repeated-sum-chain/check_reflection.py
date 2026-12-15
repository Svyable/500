# SPDX-License-Identifier: Apache-2.0
from collections import Counter
from itertools import combinations, combinations_with_replacement

def require(ok, detail):
    if not ok:
        raise AssertionError(detail)

def repeated(A):
    return {s for s,k in Counter(x+y for x,y in combinations_with_replacement(sorted(A),2)).items() if k>1}

def core(A,s):
    return {x for x in A if s-x in A}

cases=packing=sharp=gap_cases=0
U=range(-4,8)
for mask in range(1<<len(U)):
    A={x for i,x in enumerate(U) if mask>>i&1}
    R=repeated(A)
    centers=sorted({x+y for x in A for y in A})
    for s,t in combinations(centers,2):
        B=core(A,s)&core(A,t)
        require({s+t-x-y for x,y in combinations(B,2)}<=R,(A,s,t,B))
        require(len(R)>=max(0,2*len(B)-3),(A,s,t,B))
        cases+=1
        if not any(s<u<t for u in R):
            require(not any(s<x+y<t for x,y in combinations(B,2)),(A,s,t))
            gap_cases+=1
    if len(R)==2:
        s,t=sorted(R)
        B=core(A,s)&core(A,t)
        require(len(B)<=2,(A,s,t,B))
        require(all(x+y in R for x,y in combinations(B,2)),(A,s,t,B))
        total=len(core(A,s))+len(core(A,t))
        require(total<=len(A)+2,(A,total))
        packing+=1
        sharp+=total==len(A)+2
for m in range(3,101):
    A=set(range(m+1))
    require(core(A,m)&core(A,m+1)==set(range(1,m+1)),m)
    require(len(repeated(A))==2*m-3,m)
A={0,1,2,4}
require(repeated(A)=={2,4} and len(core(A,2))+len(core(A,4))==6,A)
print(f"{cases} center pairs; {gap_cases} gap cases; {packing} two-center sets ({sharp} sharp); 98 interval controls PASS")
