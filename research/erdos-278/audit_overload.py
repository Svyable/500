"""Independent all-assignment rational checks of the two-excess formula."""
from fractions import Fraction as F
from itertools import product, combinations_with_replacement
from math import prod, gcd, lcm

def check(ok, detail):
    if not ok:
        raise AssertionError(detail)

def loss(w, f, p):
    return sum((sum(v) - 1 + prod(1-x for x in v)
                for j in range(p) for v in [[x for x,y in zip(w,f) if y==j]]), F(0))

def formula(w):
    a,b,c,d = sorted(w)[:4]
    return min(a*b+a*c+b*c-a*b*c, a*d+b*c)

families = assignments = 0
for p in range(2, 5):
    for w in combinations_with_replacement([F(0),F(1,7),F(1,3),F(1,2),F(1)],p+2):
        L = formula(w)
        values = [loss(w,f,p) for f in product(range(p),repeat=p+2)]
        check(min(values)==L,(p,w,min(values),L))
        families += 1
        assignments += len(values)

crt = 0
for ds, value, shape in [((6,10,14,22),F(82,231),(1,3)),
                         ((10,14,22,26),F(1207,5005),(2,2))]:
    P=lcm(*ds)
    masks=[[sum(1<<x for x in range(P) if x%d==a) for a in range(d)] for d in ds]
    best=0
    shapes=set()
    for rs in product(*(range(d) for d in ds)):
        x=0
        for ms,a in zip(masks,rs):
            x |= ms[a]
        c=x.bit_count()
        if c>best:
            best=c
            shapes=set()
        if c==best:
            k=sum(a%2==0 for a in rs)
            shapes.add(tuple(sorted((k,len(ds)-k))))
        crt+=1
    w=[F(2,d) for d in ds]
    check(F(best,P)==value==(sum(w)-formula(w))/2,(ds,best,value))
    check(shapes=={shape},(ds,shapes,shape))

print(f"{families} weight families; {assignments} fiber assignments; {crt} actual CRT assignments")

kcases=kassign=kopt=0
for p in range(1,5):
    for k in range(4):
        n=p+k
        for shift in (1,3):
            w=[F(1,n+shift-i) for i in range(n)]
            fs=product(range(p),repeat=n)
            best=None
            winners=[]
            for f in fs:
                z=loss(w,f,p)
                kassign += 1
                if best is None or z<best:
                    best=z
                    winners=[]
                if z==best:
                    winners.append(f)
            if p>=k:
                small=min(loss(w[:2*k], g, k) for g in product(range(k),repeat=2*k))
                check(small==best,(p,k,small,best,"exact reduction"))
            for f in winners:
                check(len(set(f))==p,(p,k,f,"empty"))
                C=[i for i,x in enumerate(f) if f.count(x)>1]
                check(all(i<2*k for i in C),(p,k,f,C))
                S=set(f[:2*k])
                check(len(S)<=k,(p,k,f,S))
                check(loss(w[:2*k],f[:2*k],p)==best,(p,k,f,"restricted"))
                kopt+=1
            kcases+=1
print(f"{kcases} general-overload cases; {kassign} assignments; {kopt} optimum kernel checks")

# General CRT case (including a composite common factor).
extra=0
for p,k,ms in [(2,1,(3,5,7)),(3,1,(2,5,7,11)),(4,0,(3,5,7,11))]:
    ds=tuple(p*m for m in ms)
    P=lcm(*ds)
    masks=[[sum(1<<x for x in range(P) if x%d==a) for a in range(d)] for d in ds]
    best=0
    for rs in product(*(range(d) for d in ds)):
        v=0
        for a,mm in zip(rs,masks): v |= mm[a]
        best=max(best,v.bit_count())
        extra+=1
    w=sorted(F(1,m) for m in ms)
    small=min(loss(w[:2*k],g,k) for g in product(range(k),repeat=2*k))
    check(F(best,P)==(sum(w)-small)/p,(p,k,ms,best,small))
print(f"{extra} additional actual integer residue assignments (general reduction)")
