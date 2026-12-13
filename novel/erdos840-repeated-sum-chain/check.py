# SPDX-License-Identifier: Apache-2.0
from itertools import combinations_with_replacement
from collections import Counter

def repeated(A):
    return {s for s, r in Counter(x+y for x,y in combinations_with_replacement(sorted(A),2)).items() if r>1}

def require(p, detail):
    if not p:
        raise AssertionError(detail)

cases=0
U=list(range(-4,8))
for mask in range(1<<len(U)):
    A={x for i,x in enumerate(U) if mask>>i&1}
    R=repeated(A)
    for d in range(1,len(U)):
        B=sorted(x for x in A if x+d in A)
        r=len(B)
        if r>=2:
            chain=[B[0]+B[i]+d for i in range(1,r)]
            chain += [B[i]+B[-1]+d for i in range(1,r-1)]
            require(len(chain)==2*r-3 and len(set(chain))==len(chain) and set(chain)<=R,(A,d,chain))
            cases+=1
for m in range(2,100):
    A=set(range(m+1))
    require(repeated(A)==set(range(2,2*m-1)),m)
require(not repeated({0,1}),"zero-shift control")
print(f"{cases} positive-shift cases, 98 sharp intervals, zero-shift control PASS")
