"""Support-only defect and balanced diameter repair controls."""
from itertools import combinations, product
from collections import Counter
from math import comb

def need(p,msg):
    if not p:
        raise RuntimeError(msg)

def dif(A):
    return {x-y for x,y in product(A,repeat=2) if x>y}

def b2(A):
    return len(dif(A))==comb(len(A),2)

def check(A):
    P=dif(A)
    n=len(A)
    T=sum(d-p in P for d,p in product(P,repeat=2))
    delta=T-2*comb(n,3)
    S=Counter(sum(t) for t in product(A,repeat=3))
    nontriv=sum(v*v for v in S.values())-(n+9*n*(n-1)+36*comb(n,3))
    need(delta>=0 and nontriv==6*delta,"exact sixfold")
    need((delta==0)==(len(S)==comb(n+2,3)),"B3 iff")
    if n<2:
        return delta
    D=max(A)
    C={p for p in P if D-p in P}
    X=set(A)-{0,D}
    Y={D-x for x in X}
    need(not X&Y and X|Y<=C,"true phase disjoint")
    E=C-(X|Y)
    cross={(x,y) for x in X for y in Y if abs(x-y) in P}
    need(len(E)+len(cross)<=delta,"repair budget")
    e=len(C)-2*(n-2)
    need(e==len(E),"observable extras")
    edges={tuple(sorted((x,y))) for x,y in combinations(C,2) if abs(x-y) in P}
    need(2*comb(n-2,2)<=len(edges)<=2*comb(n-2,2)+delta-e+2*(n-2)*e+comb(e,2),"balanced clique bounds")
    return delta

count=good=0
for D in range(16):
    A=[0] if D==0 else [0,D]
    def rec(lo):
        global count,good
        if not b2(A):
            return
        count+=1
        if check(A)==0:
            good+=1
        for x in range(lo,D):
            A.append(x)
            rec(x+1)
            A.pop()
    rec(1)
need((count,good)==(560,178),"exhaustive population")
need(check([0,1,3])==1,"sharp single cross")
need(check([0,1,4,10,12,17])==61,"Bloom defect")
need(check([0,1,8,11,13,17])==61,"Bloom homometry")
P={1,3,5,6,7,8}
C={p for p in P if 8-p in P}
T=sum(d-p in P for d,p in product(P,repeat=2))
edges=sum(abs(x-y) in P for x,y in combinations(C,2))
need(len(P)==6 and T==9 and T-8==1 and len(C)==4 and edges==1,
     "weak support checks pass but balanced clique bound rejects")
print("defect controls",count,"B2 rulers;",good,"B3; exact collision count, repair bounds and rejection PASS")
