"""Independent finite controls; no huge tower allocation or native oracle."""
from itertools import product

def iterate(f,n,x):
    for _ in range(n):
        x=f(x)
    return x

def tower(f,k,n):
    if k==0: return f(n)
    return iterate(lambda x:tower(f,k-1,x),n,n)

def clipped(c,g,k,n):
    n=min(c,n)
    if k==0: return g(n)
    x=n
    for _ in range(n):
        if x==c: break
        x=clipped(c,g,k-1,x)
    return x

def cpow(c,n,e):
    x=min(c,1)
    for _ in range(e):
        if x==c: break
        x=min(c,x*n)
    return x

def m(c,k,n):
    return clipped(c,lambda a: min(c,1) if a==0 else cpow(c,a,a),k,n)

checks=0
# Arbitrary extensive maps on a bounded finite universe (not only monotone maps).
for values in product(*(range(i,5) for i in range(5))):
    f=lambda x: values[x]
    for c,k,n in product(range(5),repeat=3):
        g=lambda x:min(c,f(x))
        if clipped(c,g,k,n)!=min(c,tower(f,k,n)):
            raise SystemExit("generic clipping identity failed")
        checks+=1

for c in range(301):
    for n in range(6):
        if m(c,0,n)!=min(c,n**n):
            raise SystemExit("triangle control")
    if m(c,1,2)!=min(c,256):
        raise SystemExit("square control")
if m(1_000_000,2,2)!=1_000_000:
    raise SystemExit("million threshold")
if m(100,100,1)!=1:
    raise SystemExit("one-at-any-depth")
f=lambda x: 1 if x==3 else x
if clipped(2,lambda x:min(2,f(x)),0,3)==min(2,tower(f,0,3)):
    raise SystemExit("nonextensive mutation failed")
print("EXTENSIVE FINITE MAP CONTROLS",checks,"POLYGON THRESHOLDS PASS")

# Sharp iff, exhaustive over every map on a finite universe of five points.
# Restrict to capped implementations with absorbing cap, then compare
# the barrier test against exactness itself, including nonmonotone maps.
barrier_cases=0
for values in product(range(5),repeat=5):
    f=lambda x: values[x]
    for c in range(5):
        if f(c)<c: continue
        g=lambda x:min(c,f(x))
        barrier=all(f(x)>=c for x in range(c,5))
        exact=all(clipped(c,g,k,n)==min(c,tower(f,k,n))
                  for k in range(3) for n in range(5))
        if exact!=barrier:
            raise SystemExit("sharp barrier equivalence failed")
        barrier_cases+=1
print("CAP BARRIER IFF",barrier_cases,"FINITE MAP/CAP CASES")
