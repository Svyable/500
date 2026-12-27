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

# Period receipts on every four-state map and every starting value.
phase_checks=0
for vals in product(range(4), repeat=4):
    f=lambda x: vals[x]
    for x in range(4):
        for mu in range(5):
            for p in range(1,5):
                if iterate(f,mu+p,x)!=iterate(f,mu,x): continue
                for n in range(mu,21):
                    if iterate(f,n,x)!=iterate(f,mu+(n-mu)%p,x):
                        raise SystemExit("period witness lost phase")
                    phase_checks+=1
print("PERIOD WITNESS CONTROLS",phase_checks)

# All monotone predicates over a three-root universe (Dedekind number 20).
prune_checks=0
for table in product((False,True),repeat=8):
    if any(table[a] and not table[b] for a in range(8)
           for b in range(8) if a&b==a):
        continue
    for start in range(8):
        if not table[start]: continue
        s=start
        for _ in range(start.bit_count()):
            choices=[a for a in range(3) if s>>a&1 and table[s&~(1<<a)]]
            if not choices: break
            s &= ~(1<<min(choices))
        if not table[s] or s&start!=s or any(
            table[t] for t in range(8) if t!=s and t&s==t):
            raise SystemExit("pruning violated preservation or minimality")
        prune_checks+=1
print("MINIMAL ROOT CONTROLS",prune_checks)

# Independent modular exponentiation control for the decimal orbit.
orbit=[256,656,5056,3456,5856,2256,2656,7056,5456,7856,4256,4656,9056,
       7456,9856,6256,6656,1056,9456,1856,8256,8656,3056,1456,3856]
def direct_mod_pow(x,e,m):
    z=1%m
    for _ in range(e):
        z=z*x%m
    return z
for i,r in enumerate(orbit):
    for j in range(5):
        x=r+10000*j
        if direct_mod_pow(x,x,10000)!=orbit[(i+1)%25]:
            raise SystemExit("decimal orbit representative lift")
    if r%25!=6 or pow(r,r,10000)!=orbit[(i+1)%25]:
        raise SystemExit("decimal orbit transition")
s=(0,6)
phase=lambda x:((x[0]+x[1])%25,x[1]*6%25)
if iterate(phase,25,s)!=s or orbit[iterate(phase,1,s)[0]]!=2656:
    raise SystemExit("phase cycle or circle suffix")
if orbit[iterate(phase,(2656-4)%25,s)[0]]!=1056:
    raise SystemExit("megagon suffix")
print("DECIMAL ORBIT CONTROLS",125,"circle=2656 megagon=1056")
