"""Exact small-field audit of the signed sufficient condition in dimension four."""
from itertools import permutations, combinations, product
from collections import Counter

I = range(4)
perms = list(permutations(I))
sign = {s: (-1)**sum(s[i]>s[j] for i,j in combinations(I,2)) for s in perms}
# One representative per projective point, since changing row scale
# multiplies the signed sum by the same unit for every placement.
points = [v for v in product(range(3),repeat=4) if next(filter(bool,v),0)==1]
weights = Counter()
for u,v in product(perms,repeat=2):
    if not all(len({i,u[i],v[i]})==3 for i in I):
        continue
    t = tuple(6-i-u[i]-v[i] for i in I)
    a = sign[u]*sign[v]
    for i in I:
        a *= sign[i,t[i],u[i],v[i]]
    weights[t] += a
terms = [(t,c%3) for t,c in weights.items() if c%3]
hist = Counter()
witness = {}
for B in combinations(points,4):
    vals = {s:B[0][s[0]]*B[1][s[1]]*B[2][s[2]]*B[3][s[3]] for s in perms}
    if sum(sign[s]*vals[s] for s in perms)%3==0:
        continue
    # r maps label to slot, the inverse placement. Its sign is a unit.
    safe = sum(sum(c*vals[t[r[0]],t[r[1]],t[r[2]],t[r[3]]] for t,c in terms)%3!=0 for r in perms)
    hist[safe]+=1
    witness.setdefault(safe,B)
print(sorted(hist.items()))
print(sum(hist.values()),min(hist),witness[min(hist)])
if sum(hist.values()) != 40*39*36*27//24 or min(hist)!=9:
    raise ValueError("unexpected count")
