# SPDX-License-Identifier: Apache-2.0
from itertools import combinations, combinations_with_replacement
from collections import Counter
from math import comb

def require(ok, detail):
    if not ok:
        raise AssertionError(detail)

def run(A):
    counts=Counter(x+y for x,y in combinations_with_replacement(sorted(A),2))
    R={s for s,k in counts.items() if k>1}
    q=len(R)
    cores={s:{x for x in A if s-x in A} for s in R}
    cap=(q+3)//2
    I=sum(map(len,cores.values()))
    M=sum(len(cores[s]&cores[t]) for s,t in combinations(R,2))
    require(all(len(cores[s]&cores[t])<=cap for s,t in combinations(R,2)),(A,R))
    require(I<=len(A)+M<=len(A)+comb(q,2)*cap,(A,R,I,M))
    D=sum(k-1 for k in counts.values())
    diag=sum(2*x in R for x in A)
    require(2*D+2*q==I+diag,(A,D,I,diag))
    require(2*D+q<=len(A)+comb(q,2)*cap,(A,D,q))
    return len(list(combinations(R,2))),q

pairs=0
qsmall=0
for mask in range(1<<12):
    A={i-4 for i in range(12) if mask>>i&1}
    p,q=run(A)
    pairs+=p
    qsmall+=q<=2
A=set(range(5))
require(sum(len({x for x in A if s-x in A}) for s in [4,5])>len(A)+2,"cover falsifier")
print(f"4096 sets, {pairs} repeated-center pairs, {qsmall} at most two centers; packing and written deficit identity PASS")
