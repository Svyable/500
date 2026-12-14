"""Exact independent checks of residue-slot routing and sharp prefix construction."""
from itertools import product
from math import factorial,gcd

def need(x,msg):
    if not x: raise SystemExit(msg)
def unit(r): return gcd(r,30)==1
def gap(t): return 2 if t<3 else 4
def route(r,t):
    if t<3:
        if r==11: return (0,t) if t<2 else (2,0)
        if r==17: return (0,1) if t==0 else (2,t-1)
        return (0,0) if t==0 else (2,t-1)
    if r==7: return (0,t-3)
    if r==13: return (0,1) if t==3 else (4,0)
    return (4,t-3)
slots=[]
for r,t in product(range(30),range(5)):
    if unit(r) and unit((r+gap(t))%30):
        d,s=route(r,t)
        need(d in (0,gap(t)) and 0<=s<2,"invalid route")
        slots.append(((r+d)%30,s))
need(len(slots)==len(set(slots))==15,"capacity collision")
for a,b,c in product(range(2),range(3),range(5)):
    need(any(all(not(z%2!=a and z%3!=b and z%5!=c) or unit((z+t)%30)
                 for z in range(30)) for t in range(30)),"normalization")
def primes(k):
    return [p for p in range(2,k+1) if all(p%d for d in range(2,int(p**.5)+1))]
def count(U,g): return sum(x+g in U for x in U)
for k in range(301):
    M=30*factorial(k)
    loc=lambda i:M*(i//5)+[0,2,6,8,12][i%5]
    U={loc(i) for i in range(k)}
    need(len(U)==k,"cardinality")
    for p in primes(k): need(len({x%p for x in U})<p,"admissibility")
    need(min(count(U,2),count(U,4))==2*k//5,"sharp construction")
    for j in range(2*k//5):
        for c in [0,1]:
            i=5*(j//2)+2*(j%2)+c
            need(i+1<k and loc(i+1)-loc(i)==2+2*c,"index")
# Exhaust all subfamilies of a full normalized period plus endpoints.
W=[x for x in range(61) if unit(x)]
for mask in range(1<<len(W)):
    U={x for i,x in enumerate(W) if mask>>i&1}
    e2,e4=count(U,2),count(U,4)
    need(3*e2+2*e4<=2*len(U),"weighted bound")
    for g in [2,4]:
        E={x for x in U if x+g in U}
        need(not(E & {x+g for x in E}),"not matching")
# Without mod 5, the six-vertex path starts with gap 2 and violates bound.
U={0,2,6,8,12,14}
need(3*count(U,2)+2*count(U,4)>2*len(U),"missing falsifier")
print("PASS 15 slots; 30 phase choices; 301 sharp constructions; 65536 subsets; mod-five falsifier")

# Independent additive closure, without the priority order of the Lean induction.
blocks = [{0}, {0, 2}, {2, 6}, {0, 2, 6}, {2, 6, 8, 12}, {0, 2, 6, 8},
          {0, 2, 6, 8, 12}, {86, 90, 92, 96, 98, 102}]
base = set.union(*blocks)
for p in primes(len(base)):
    need(len({x % p for x in base}) < p, "incompatible blocks")
increments = [(len(U), count(U, 2), count(U, 4)) for U in blocks]
levels = [{(0, 0)}]
total = 1
for k in range(1, 101):
    achieved = {(a + x, b + y) for length, x, y in increments if length <= k
                for a, b in levels[k - length]}
    expected = {(a, b) for a in range(k // 2 + 1) for b in range(k // 2 + 1)
                if 3*a + 2*b <= 2*k}
    need(achieved == expected, f"region mismatch at {k}")
    levels.append(achieved)
    total += len(achieved)
print(f"PASS {total} exact profiles over sizes 0 through 100")
