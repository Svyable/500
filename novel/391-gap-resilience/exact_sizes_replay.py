"""Independent exact arithmetic controls for the all-cardinality result."""
from itertools import combinations
from math import gcd, factorial

GAPS=(2,4,6,8,10,12)
C=(
(6,8,12,14,18,24,26,32,36,38,42),
(48,54,56,62,66,68,74,78),
(84,92,96,98,102,104,108,116),
(122,126,132,134,138,144,146,152),
(158,162,164,168,174,176,182,186,188,192,194),
(204,206),
)
def check(cond, why):
    if not cond: raise RuntimeError(why)
def ec(S,g):
    return sum(x+g in S for x in S)
R={r:i for i,c in enumerate(C) for r in c}
check(set(R)=={r for r in range(210) if gcd(r+5,210)==1},"wheel")
for r,i in R.items():
    for g in (2,4,8,10):
        s=(r+g)%210
        if s not in R: continue
        if g==10 and (i in (1,3,5) or R[s] in (1,3,5)): continue
        check(r+g<210 and i==R[s],(r,g,s))
tested=0
for i,c in enumerate(C):
    for k in range(len(c)+1):
        for t in combinations(c,k):
            S=set(t); e2,e4,e8,e10=(ec(S,g) for g in (2,4,8,10))
            check(e2+e4+e8<=k,(i,t))
            if e2+e4+e8==k:
                charge=3*(e2+e4)-k-3*e10
                check(charge>=0,(i,t,"negative charge"))
                check(i not in (1,3,5) or k==0,(i,t,"tree"))
                check(charge!=0 or k%9==0,(i,t,"zero charge"))
            tested+=1
def value(n):
    m,r=divmod(n,9)
    return 3*m+(r>=4)+(r>=7)
def matching(S,g):
    available=set(S); count=0
    for x in sorted(S):
        if x in available and x+g in available:
            available.remove(x); available.remove(x+g); count+=1
    return count
B=(0,2,8,12,6,18,20,26,30)
for n in range(100):
    m,r=divmod(n,9); M=210*factorial(n)
    S={M*i+x for i in range(m) for x in B}|{M*m+x for x in B[:r]}
    check(len(S)==n,n)
    for p in range(2,n+1):
        if all(p%d for d in range(2,int(p**0.5)+1)):
            check(len({x%p for x in S})<p,(n,p))
    for g in GAPS: check(matching(S,g)>=value(n),(n,g))
print("EXACT_SIZES_REPLAY=0",tested,"component subsets; 100 cardinalities")

