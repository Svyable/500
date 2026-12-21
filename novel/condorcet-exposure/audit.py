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

# Ordered two-seat dual, all 20 prescribed pairs times 56 directed ballots.
thirty = [s for s in mixed if len(s & A) == 1]
assert len(thirty) == 30
checks = 0
for c in B:
    for d in B-{c}:
        pair = [s for s in thirty if {c,d} <= s]
        assert len(pair) == 3
        for x in V:
            for y in V-{x}:
                def secure(s):
                    return x in s or (x in B and y in s)
                assert (sum(map(secure,thirty))+11*sum(map(secure,pair))
                        >= 21 + 30*(x in (c,d)))
                checks += 1
print('Two-seat checks', checks)

# Self-referee the unrestricted forced-seat statement on finite profiles.
from random import Random
rng = Random(279)
def check_anchor(p):
    n = len(p)
    outcomes = {s:min(sum(i in s or (j in s and i != x) for i,j in p)
                      for x in V-s) for s in teams}
    for c in V:
        m = sum(i == c for i,j in p)
        score = max(v for s,v in outcomes.items() if c in s)
        assert 63*score >= 22*n + 41*m
        if 779*m >= 212*n:
            assert 19*score >= 10*n
for p in [[],tight,cycle,primitive]:
    check_anchor(p)
for count in range(1,101):
    check_anchor([tuple(rng.sample(range(8),2)) for _ in range(count)])
    check_anchor([(0,1)]*count + [tuple(rng.sample(range(8),2)) for _ in range(count)])
print("Prescribed-seat checks", 8*204)
# With a dummy prescribed seat and a 3-cycle plus four-block, the two
# remaining seats need not give 10/19. This is not a counterexample
# to the unanchored problem.
residual = [(0,1),(1,2),(2,0)]*3 + list(combinations(range(3,7),2))
def best_fixed(p,c):
    return max(min(sum(i in s or (j in s and i != x) for i,j in p)
                   for x in V-s) for s in teams if c in s)
print("Control with dummy seat",best_fixed(residual,7),len(residual))
assert 19*best_fixed(residual,7)<10*len(residual)

for g in range(1,8):
    for m in [0,4*g-1,4*g,4*g+1]:
        p = residual*g+[(7,0)]*m
        assert (19*best_fixed(p,7) >= 10*len(p)) == (m >= 4*g)
        assert max(19*best_fixed(p,c) for c in V) >= 10*len(p)
print("Boundary checks", 28)
