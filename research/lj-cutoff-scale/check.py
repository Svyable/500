from fractions import Fraction as Q
from itertools import product, combinations

def E(xs,c,t):
    return sum((x*t)**2-x*t for x in xs if x*t>=c)

def vertex(xs):
    return sum(xs)/(2*sum(x*x for x in xs)) if xs else Q(0)

def candidates(xs,c):
    cuts={c/x for x in xs}
    return {Q(0)}|cuts|{vertex([x for x in xs if x*t>=c]) for t in cuts}

def oracle(xs,c):
    # independent full-subset scan; include all threshold limits and stationary values
    vals=[Q(0)]
    for k in range(1,len(xs)+1):
        for ids in combinations(range(len(xs)),k):
            selected=[xs[i] for i in ids]
            low=max(c/x for x in selected)
            outside=[c/x for j,x in enumerate(xs) if j not in ids]
            high=min(outside) if outside else None
            if high is not None and low>=high: continue
            t=max(low,vertex(selected))
            if high is not None and t>=high: t=high
            vals.append(sum((x*t)**2-x*t for x in selected))
    return min(vals)

count=0
for n in range(1,6):
    for xs in product([Q(1,4),Q(1,2),Q(1),Q(2),Q(4)], repeat=n):
        for c in [Q(1,8),Q(1,2),Q(1)]:
            cs=candidates(xs,c)
            if not len(cs)<=2*n+1: raise ValueError("candidate cardinality")
            if min(E(xs,c,t) for t in cs)!=oracle(xs,c): raise ValueError("oracle mismatch")
            if not all(E(xs,c,t)>=min(E(xs,c,z) for z in cs) for t in [Q(1,7),Q(1,2),Q(1),Q(3)]): raise ValueError("dominance")
            count+=1
xs=[Q(1),Q(1,64)]; c=Q(64,729)
if not E(xs,c,Q(1,2))<E(xs,c,vertex(xs)): raise ValueError("cutoff witness")
print("Exact fixed-shape cutoff checks:",count)
print("Cutoff falsifier:",E(xs,c,Q(1,2)),E(xs,c,vertex(xs)),vertex(xs))
