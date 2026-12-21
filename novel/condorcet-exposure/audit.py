"""Independent integer replay over all distinguished triples, no solver."""
from itertools import combinations

V = frozenset(range(8))
teams = list(map(frozenset, combinations(V, 3)))


def audit(profile):
    n = len(profile)
    scores = {s: {c: sum(x in s or (x != c and y in s) for x,y in profile)
                  for c in V-s} for s in teams}
    best = max(min(r.values()) for r in scores.values())
    target = (10*n-1)//19
    slack = []
    for a in teams:
        back = sum(x not in a and y in a for x,y in profile)
        charge = 0
        for s in teams:
            w = [0,4,11,0][len(s & a)]
            if not w:
                continue
            secure = sum(x in s or (x not in a and y in s) for x,y in profile)
            charge += w * max([0]+[secure-scores[s][c] for c in V-s-a])
        slack.append(150*n + 43*back - charge - 285*target)
    return best, max(slack), sum(min(r.values()) for r in scores.values())-56*target


cycle = [(i,(i+1)%8) for i in range(8)]
tight = [(0,1),(1,2),(2,0)]*3 + list(combinations(range(3,8),2))
for p in (cycle, cycle*5, tight):
    print(len(p),audit(p))
assert audit(cycle)[0:2] == (5,35)
assert audit(cycle*5)[0:2] == (25,-110)
assert audit(tight)[0] == 10

# Adjacent arcs have multiplicity six, all others five.
primitive = cycle*5 + cycle[:2]
assert audit(primitive) == (26,-95,-30)
print(len(primitive),audit(primitive))
