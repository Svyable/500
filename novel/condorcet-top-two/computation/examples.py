from itertools import combinations
from collections import Counter
def audit(m,ballots):
    V=set(range(m))
    by_type={}
    for s in combinations(range(m),3):
        scores=[]
        for c in V.difference(s):
            rankings=[list(dict.fromkeys([i,j,c]+list(range(m)))) for i,j in ballots]
            a=sum(any(r.index(x)<r.index(c) for x in s) for r in rankings)
            assert a==sum(i in s or (j in s and i!=c) for i,j in ballots)
            scores.append(a)
        by_type.setdefault(len(set(s)&({0,2,6,7} if m==9 else {0,1,2})),[]).append(min(scores))
    print(m,{k:dict(Counter(v)) for k,v in sorted(by_type.items())})
    return max(map(max,by_type.values()))
eight=[(0,1),(1,2),(2,0)]*3+[(3,4),(3,7),(4,5),(4,6),(5,3),(5,6),(6,3),(6,7),(7,4),(7,5)]
nine=[(2,0)]*3+[(6,0)]*2+[(7,6)]*3+[(B[i],B[(i+d)%5]) for B in [[1,3,4,5,8]] for i in range(5) for d in [1,2]]
assert len(eight)==19 and audit(8,eight)==10
assert len(nine)==18 and audit(9,nine)==9
