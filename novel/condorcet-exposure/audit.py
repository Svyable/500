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

# The conditioned distribution uses exactly 15 mixed triples, with
# every B first choice c appearing in all of them. Test each ballot.
A = frozenset(range(3))
B = V - A
mixed = [s for s in teams if s & A and s & B]
checks = 0
for c in B:
    block = [s for s in mixed if c in s]
    assert len(block) == 15
    counts = []
    for x in V:
        for y in V - {x}:
            count = sum(x in s or (x in B and y in s) for s in block)
            assert count >= 6 + 9*(x == c)
            counts.append(count)
            checks += 1
    assert min(counts) == 6
# Exercise the two branches at the 19-for-5 boundary.
for extra in ([ (3,0) ]*19, [(i%8,(i+1)%8) for i in range(19)]):
    p = tight*5 + extra
    assert len(p) == 114
    assert max(min(sum(x in s or (y in s and x != c) for x,y in p)
                   for c in V-s) for s in mixed) >= 60
print("Conditioned ballot checks", checks)
