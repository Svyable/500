#!/usr/bin/env python3
"""Independent exact checks for finite pieces; not a Lean proof."""
from fractions import Fraction as Q
from math import factorial, gcd, lcm, comb
from itertools import combinations, permutations

def need(b, msg):
    if not b: raise ValueError(msg)

# PR54 scalar margin retuning, exact rationals.
L=Q(524); t=Q(631,500000000); d=Q(1,800000000)
b=2*(Q(11,43)+Q(11,43)**3/3)
u=2*L*t; v=4*L*t; w=2*t+v/2+v*v/8
margins=[t/2-d,Q(1,2)-u,Q(1,2)-w,
 ((Q(1,4)-Q(242,1000)-u/8)*L-Q(41,10))*t-3*d,
 2*b*t/L-t*t-t**4/2-2*d,b*t-v*v/16-w*w/8-2*d]
need(b==Q(124696,238521) and all(m>0 for m in margins),"retuning margins")
print("PASS all six rational retuning margins")

# Exact small-length recurrence, using published bounds (not reproving those).
known=[3,4,6,9,10,13,16,20,27]
def passes(n,k): return n*(k*2**n)**2 < 32*3**(2*n)
need(all(passes(n,k) for n,k in enumerate(known,1)),"small lengths")
for seed,expected in [(40,list(range(68,73))),(39,[])]:
    k=seed; bad=[]
    for n in range(10,73):
        if n>10:k=3*k//2
        if not passes(n,k):bad.append(n)
    need(bad==expected,"finite gap")
print("PASS exact 68..72 gap; T(10)<=39 suffices")

# All possible alternating path types, and exhaustive finite residue controls.
for start in (2,4):
    for n in range(1,9):
        s=[0]
        for j in range(n-1):
            s.append(s[-1]+(start if j%2==0 else 6-start))
        allowed=len({a%5 for a in s})<5
        if allowed:
            e2=sum(y-x==2 for x,y in zip(s,s[1:]))
            e4=n-1-e2
            need(3*e2+2*e4<=2*n,"path bound")
        if n >= (6 if start==2 else 7):
            need(not allowed,"long path accepted")

def e(U,g): return sum(a+g in U for a in U)
def adm(U):
    for p in (2,3,5,7,11,13,17,19):
        if p<=len(U) and len({a%p for a in U})==p:return False
    return True
tested=0
for mask in range(1<<18):
    U={i for i in range(18) if mask>>i&1}
    if not adm(U):continue
    need(3*e(U,2)+2*e(U,4)<=2*len(U),"admissible bound")
    for g in (2,4):
        need(not any(a-g in U and a+g in U for a in U),"not a matching")
    tested+=1
block=[0,2,6,8,12]
for k in range(1,101):
    W=20*factorial(max(k,5)); q,r=divmod(k,5)
    U={i*W+b for i in range(q) for b in block}
    U.update(q*W+b for b in block[:r])
    need(len(U)==k and min(e(U,2),e(U,4))==2*k//5,"attainment")
    for p in range(2,k+1):
        if all(p%a for a in range(2,int(p**.5)+1)):
            need(len({a%p for a in U})<p,"attainment admissibility")
print("PASS simultaneous resilience",tested,"admissible subsets; 100 witnesses")

# Sharp abstract higher cancellation, +/- weights on disjoint swaps.
for depth in range(0,5):
    n=2*(depth+1)
    words=[]
    for mask in range(1<<(depth+1)):
        perm=list(range(n))
        for i in range(depth+1):
            if mask>>i&1:perm[2*i],perm[2*i+1]=perm[2*i+1],perm[2*i]
        words.append((perm,(-1)**mask.bit_count()))
    for k in range(depth+1):
        for pos in combinations(range(n),k):
            sums={}
            for perm,weight in words:
                key=tuple(perm[i] for i in pos)
                sums[key]=sums.get(key,0)+weight
            need(all(x==0 for x in sums.values()),"slice cancellation")
print("PASS sharp permutation cancellation through depth 4")

# Last-round two-residue obstruction for all first-row-fixed coordinate
# permutations of missing labels in ranks 2..8. A signed swap has the same labels.
for n in range(2,9):
    for missing in permutations(range(n)):
        other=tuple(1-j if j<2 else j for j in missing)
        need(missing!=other,"two residue fields agree on final move")
print("PASS incompatible last-round permutations ranks 2..8")

# Reconstruct #45 P17 exact CRT seed and verify scaled-window amplification.
edges=[(0,3),(3,0),(0,7),(0,10),(4,3),(3,7),(7,0),(3,10),(7,3),
       (4,10),(10,0),(7,7),(10,3),(7,10),(10,7),(14,0),(14,3)]
Q0=factorial(63); m=190*Q0+1; N=m+63*Q0
A=[m+Q0*(2*w+v) for w,v in edges]
X,P=0,1
for (w,v),a in zip(edges,A):
    need(gcd(P,a)==1,"seed pairwise coprimality")
    X+=P*((2*Q0*w-X)*pow(P,-1,a)%a); P*=a
x=X+P*(m+1)-m
def offsets(a,x,N):
    return {j*a-x for j in range(x//a+1,(x+3*N-1)//a+1)}
base=set().union(*(offsets(a,x,N) for a in A))
need(len(base)==16 and len(A)==17 and max(A)<N,"seed")
for copies in range(1,9):
    L=lcm(*A); P=L*factorial(copies)
    M=max(A)+copies*N+1
    scales=[1+(M+i)*P for i in range(copies)]
    need(all(gcd(a,b)==1 for a,b in combinations(scales,2)),"scale coprimality")
    N1=max(scales)*max(A)
    need(N1<=min(scales)*N,"slack")
    # x1=x mod L; solve x1=x+L*y and x1=k*x mod kL.
    y,B=0,1
    for k in scales:
        need((k-1)*x%L==0,"compatible phase")
        residue=((k-1)*x//L)%k
        y+=B*((residue-y)*pow(B,-1,k)%k); B*=k
    x1=x+L*y
    labels=[k*a for k in scales for a in A]
    need(len(set(labels))==17*copies and max(labels)<=N1,"distinct labels")
    actual=set()
    for k in scales:
        need((x1-k*x)%(k*L)==0,"CRT")
        for a in A:
            cur=offsets(k*a,x1,N1)
            need(cur<={k*b for b in offsets(a,x,N)},"non-subset menu")
            actual.update(cur)
    need(len(actual)<=16*copies,"amplified upper bound")
print("PASS exact CRT amplification copies 1..8")

# Matching stability arithmetic, including the omitted-four-set threshold.
need(comb(8,4)//2==35,"two disjoint triples")
need(comb(12,4)*comb(8,4)//6==5775 and 5775//35==165,"small-set obstruction")
need(2**14-sum(comb(14,i) for i in range(4))==15914,"large layer")
need(comb(13,2)-comb(10,2)+1==34,"Hilton-Milner arithmetic")
print("PASS e14 stability thresholds")
