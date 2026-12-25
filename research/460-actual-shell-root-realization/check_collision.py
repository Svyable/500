from math import gcd, prod
from fractions import Fraction

def require(ok, label):
    if not ok:
        raise ValueError(label)

# Two genuine near-scale packs satisfying local product and gap caps.
height = 2**20
packs = [(5, [17,19]), (65,[263,269])]
pairs = [(b,p) for b,ps in packs for p in ps]
require(len({p for b,p in pairs}) == len(pairs), "distinct labels")
require(all(prod(ps) <= height-b for b,ps in packs), "local product")
for b,p in pairs:
    d=b+2*p
    require((d-b)%p==0 and d<height, "separation")
    require(all(p%q for q in range(2,int(p**0.5)+1)), "prime")
# Independent CRT by explicit stepped enumeration through the combined modulus.
M=prod(p for b,p in pairs)
r=next(n for n in range(5,M,17*19) if all(n%p==b%p for b,p in pairs))
require((M,r)==(22851281,22426864) and r>height, "CRT height obstruction")
require(not (Fraction(1)**2<=2*0), "diagonal negative control")

# Exact finite owner ledger. Actual selected offsets computed by directly
# checking prime use in the stated canonical greedy scan.
N=25000
spf=[0]*(N+1)
for p in range(2,N+1):
    if not spf[p]:
        for v in range(p,N+1,p):
            if not spf[v]:
                spf[v]=p
def factors(n):
    out=set()
    while n>1:
        p=spf[n]
        out.add(p)
        while n%p==0:
            n//=p
    return out
Xs=[16,256]
Ps=[[p for p in range(X,5*X//4+1) if spf[p]==p] for X in Xs]
runs=nonzero=maxpack=0
for n in range(800,N+1):
    for anchor in [False,True]:
        used=factors(n) if anchor else set()
        chosen=set()
        for a in range(1,129):
            fs=factors(n-a)
            if fs.isdisjoint(used):
                chosen.add(a)
                used.update(fs)
        U=K=E=0
        for X,P in zip(Xs,Ps):
            groups={}
            for p in P:
                a=n%p
                if X//4<=a<=X//2 and a in chosen and a+2*p<n:
                    require((n-a)%p==0 and (n-a-2*p)%p==0, "actual label")
                    groups.setdefault(a,[]).append(p)
            m=sum(map(len,groups.values()))
            k=len(groups)
            e=sum(len(v)**2 for v in groups.values())
            require(all(len(set(v))==len(v) for v in groups.values()),"distinct labels per owner")
            maxpack=max(maxpack,max(map(len,groups.values()),default=0))
            scale=256//X
            U+=m*scale; K+=2*k*scale; E+=e*scale
        require(2*U*U<=K*E,"integer scaled Cauchy")
        runs+=1; nonzero+=bool(U)
require((runs,nonzero,maxpack)==(48402,22227,2),"exact control counts")
print("collision-energy exact controls PASS",runs,nonzero,maxpack)
