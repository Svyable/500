"""Independent exact CRT / coverage tests; no assertions stripped by -O."""
from itertools import combinations, product
from math import gcd, prod, lcm
from fractions import Fraction

def check(c, data):
    if not c:
        raise AssertionError(data)

def factors(n):
    out = {}
    p = 2
    while p*p <= n:
        while n % p == 0:
            out[p] = out.get(p, 1)*p
            n //= p
        p += 1
    if n != 1:
        out[n] = n
    return out

cases = assignments = 0
for L in [12,18,24,30,36,40,42,48,60,72]:
    ds = [d for d in range(2,L+1) if L%d==0]
    pp = factors(L)
    masks = {d: [sum(1<<x for x in range(r,L,d)) for r in range(d)] for d in ds}
    for k in range(5):
        for a in combinations(ds,k):
            if prod(a) > 50_000: continue
            constraints = [dict() for _ in a]
            eligible = True
            for p,m in pp.items():
                users = sorted((factors(d)[p],i) for i,d in enumerate(a) if p in factors(d))
                if sum(m//d for d,i in users) > m:
                    eligible = False
                    break
                used = set()
                for d,i in users:
                    r = next(x for x in range(m) if x not in used)
                    constraints[i][d] = r%d
                    added = set(range(r%d,m,d))
                    check(not used & added,(L,a,"local overlap"))
                    used |= added
            if not eligible: continue
            r = [next(x for x in range(d) if all(x%q==v for q,v in c.items()))
                 for d,c in zip(a,constraints)]
            achieved = 0
            for d,ri in zip(a,r):
                achieved |= masks[d][ri]
            best = 0
            for cs in product(*(masks[d] for d in a)):
                covered = 0
                for c in cs: covered |= c
                best = max(best,covered.bit_count())
                assignments += 1
            check(achieved.bit_count()==best,(L,a,r,best))
            formula = Fraction(0)
            for n in range(1,len(a)+1):
                for sub in combinations(a,n):
                    if all(gcd(x,y)==1 for x,y in combinations(sub,2)):
                        formula += Fraction((-1)**(n+1),prod(sub))
            check(formula*L == best,(L,a,formula,best))
            cases += 1
print(f"{cases} capacity instances; {assignments} competing assignments; CRT, optimum, and formula checked")
