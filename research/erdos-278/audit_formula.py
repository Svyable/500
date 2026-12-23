"""Exact independent CRT incidence-polynomial checks, including composite bases."""
from itertools import combinations, combinations_with_replacement, product
from math import gcd, prod

def check(c,data):
    if not c: raise AssertionError(data)

cases = subsets = assignments = 0
for p,E in [((2,3),(2,2)),((2,5),(3,1)),((3,5),(2,1)),
            ((4,9),(1,1)),((6,5),(1,2)),((2,3,5),(1,1,1)),
            ((4,25),(2,1)),((2,3),(3,2))]:
    m=[q**d for q,d in zip(p,E)]
    L=prod(m)
    types=list(product(*(range(d+1) for d in E)))
    for k in range(5):
        for ts in combinations_with_replacement(types,k):
            mods=[prod(q**a for q,a in zip(p,t)) for t in ts]
            if prod(mods)>12000: continue
            req=[{} for _ in ts]
            feasible=True
            for j,(q,M) in enumerate(zip(p,m)):
                ds=sorted((q**t[j],i) for i,t in enumerate(ts) if t[j])
                if sum(M//d for d,i in ds)>M:
                    feasible=False; break
                used=set()
                for d,i in ds:
                    x=next(x for x in range(M) if x not in used)
                    req[i][d]=x%d
                    fiber=set(range(x%d,M,d))
                    check(not (fiber & used),(p,E,ts,"packing"))
                    used |= fiber
            if not feasible: continue
            r=[next(x for x in range(d) if all(x%q==v for q,v in c.items()))
               for d,c in zip(mods,req)]
            masks=[[sum(1<<x for x in range(v,L,d)) for v in range(d)] for d in mods]
            chosen=[ms[a] for ms,a in zip(masks,r)]
            allbits=(1<<L)-1
            value=0
            for k0 in range(1,k+1):
                for S in combinations(range(k),k0):
                    compatible=all(sum(ts[i][j]>0 for i in S)<=1 for j in range(len(p)))
                    coprime=all(gcd(mods[i],mods[j])==1 for i,j in combinations(S,2))
                    check(compatible==coprime,(ts,S,"compatibility"))
                    expected=L//prod(mods[i] for i in S) if compatible else 0
                    z=allbits
                    for i in S: z &= chosen[i]
                    check(z.bit_count()==expected,(ts,S,"intersection",expected))
                    value+=(-1)**(k0+1)*expected
                    subsets+=1
            best=0
            for cs in product(*masks):
                z=0
                for c in cs:z|=c
                best=max(best,z.bit_count())
                assignments+=1
            check(best==value,(p,E,ts,best,value))
            cases+=1
print(f"{cases} capacity families; {subsets} nonempty subfamilies; {assignments} competing residue assignments")
