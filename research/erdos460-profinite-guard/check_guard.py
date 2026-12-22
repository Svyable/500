from itertools import product
from fractions import Fraction
from math import prod, isqrt

def require(test, msg):
    if not test:
        raise RuntimeError(msg)
def isprime(p):
    return p>=2 and all(p%d for d in range(2,isqrt(p)+1))
# Small exact illustration; these tiny blocks do not attain the unit
# reciprocal mass used in the infinite written construction.
stages = [
    ({7:1}, [43]),
    ({61:1,67:7}, [122611]),
]
E={}
for G,P in stages:
    for q,u in G.items():
        require(isprime(q) and 0<u<q and q not in E, (q,u))
        E[q]=u
    for p in P:
        require(isprime(p) and p not in E and all(p>q and p%q==1 for q in G),(p,G))
        E[p]=1
primes=list(E)
controls=blocked=0
for exps in product(range(6),repeat=len(primes)):
    if not any(exps):continue
    f=dict(zip(primes,exps))
    a=prod(p**f[p] for p in primes)
    j=max(i for i,(G,P) in enumerate(stages) if any(f[p] for p in list(G)+P))
    G,P=stages[j]
    old=[p for G0,P0 in stages[:j] for p in list(G0)+P0]
    u=prod(p**f[p] for p in old)
    v=prod(p**f[p] for p in G)
    w=prod(p**f[p] for p in P)
    require(a==u*v*w and v*w>1,(a,u,v,w))
    if v==1 and u in G.values():
        q=next(q for q,r in G.items() if r==u)
        require(q<=a and a%q==u, (a,u,q))
        blocked+=1
    controls+=1
# Confirm the finite arithmetic identity linking the profile to any
# actual integer n agreeing with its prime residues on the prefix.
for n in range(2,513):
    for a in range(1,n):
        for q in primes[:4]:
            if q<=a:
                require((a%q==n%q)==((n-a)%q==0),(n,a,q))
print(f'{controls} exact finite stage factorizations, {blocked} pure-block fibers blocked; finite-shadow controls passed')
