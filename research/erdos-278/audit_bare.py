"""Independent exact enumeration of the bare capacity theorem."""
from fractions import Fraction
from itertools import combinations, combinations_with_replacement, product
from math import gcd, lcm, prod

def check(ok, msg):
    if not ok:
        raise AssertionError(msg)

def factors(n):
    out = {}
    p = 2
    while p*p <= n:
        while n % p == 0:
            out[p] = out.get(p, 0) + 1
            n //= p
        p += 1
    if n > 1:
        out[n] = 1
    return out

families = assignments = 0
for size in range(4):
    for ds in combinations_with_replacement(range(1, 13), size):
        fs = list(map(factors, ds))
        ps = set().union(*fs)
        if any(sum(Fraction(1, p**f[p]) for f in fs if p in f) > 1 for p in ps):
            continue
        L = lcm(*ds)
        if L > 180:
            continue
        score = Fraction()
        for k in range(1, size+1):
            for ss in combinations(ds, k):
                if all(gcd(a,b) == 1 for a,b in combinations(ss,2)):
                    score += Fraction((-1)**(k+1), prod(ss))
        masks = [[sum(1<<x for x in range(L) if x % d == a)
                  for a in range(d)] for d in ds]
        best = 0
        for rs in product(*(range(d) for d in ds)):
            mask = 0
            for i,r in enumerate(rs):
                mask |= masks[i][r]
            best = max(best, mask.bit_count())
            assignments += 1
        check(Fraction(best,L) == score, (ds,best,score))
        # Negative representatives and a nonminimal common period.
        for i,d in enumerate(ds):
            for a in (-2*L-1,-L,-1,0,d-1):
                check(all((x-a)%d == 0 if (x-a%(2*L))%d == 0
                          else (x-a)%d != 0 for x in range(2*L)), (d,a))
        families += 1
print(f"{families} positive-modulus capacity families, {assignments} competing assignments")
