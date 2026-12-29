"""Independent finite audit of the two proof orders, using rational arithmetic."""
from fractions import Fraction as Q
from itertools import product
from math import isqrt

def formula(m,k):
    return {"Y":frozenset(range(1,m+1))} | {
        i:frozenset(m+i*k+j+1 for j in range(k)) for i in range(m)
    } | {(i,j):frozenset((-i-1,-(m+i*k+j+1))) for i in range(m) for j in range(k)}

def law(m,k,early):
    q=Q(1,2**k)
    r=1-q if early else Q(1)
    p={"Y":r**m/2**m}
    for i in range(m):
        p[i]=q*(r**i if early else Q(1,2**(i+1)))
        for j in range(k):
            p[i,j]=r**(m-1)/2**(i+j+2)
    return p

def check(b):
    if not b:
        raise ValueError("failed control")

def route(m,k,early):
    F=formula(m,k)
    n=m*(k+1)
    seen={c:0 for c in F}
    essential=set()
    for bits in product([False,True],repeat=n):
        false={c for c,lits in F.items() if all(bits[abs(l)-1] != (l>0) for l in lits)}
        if len(false)==1:
            essential.update(false)
        hit=[next((j for j in range(k) if bits[m+i*k+j]),None) for i in range(m)]
        sel=next((i for i in range(m) if bits[i]),None)
        if early and None in hit:
            leaf=hit.index(None)
        elif sel is None:
            leaf="Y"
        else:
            leaf=sel if hit[sel] is None else (sel,hit[sel])
        check(leaf in false)
        seen[leaf]+=1
    check(essential==set(F))
    check({c:Q(a,2**n) for c,a in seen.items()}==law(m,k,early))

S=10**12
def lo(q):
    return isqrt(q.numerator*S*S//q.denominator)

def enclosure(m,k,early):
    F=formula(m,k)
    p=law(m,k,early)
    check(sum(p.values())==1 and all(0<x<=Q(1,2**len(F[c])) for c,x in p.items()))
    n=m*(k+1)
    a=S+sum(lo(sum(p[c] for c,L in F.items() if v in L or -v in L)) for v in range(1,n+1))
    b=sum(lo(x) for x in p.values())
    return Q(a,b+len(p)), Q(a+n,b)

for m,k in [(1,1),(1,3),(2,3),(3,2),(3,3)]:
    for early in (True,False):
        route(m,k,early)
print("Exhaustive assignment routes and clause deletion controls OK")
for m,early,above in [(12,True,False),(13,True,True),(13,False,False)]:
    lower,upper=enclosure(m,3,early)
    check(lower>1)
    check((lower-1)**2>2 if above else (upper-1)**2<2)
    print("m",m,"k 3","blocks first" if early else "selectors first",
          "strict rational enclosure",lower,upper,"approx",float(lower))
