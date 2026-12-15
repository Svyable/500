"""Independent arithmetic replay of the six-gap certificate.

This checker is not an input to the Lean proof. It independently finds
a distinct-endpoint routing for the mod-210 wheel by augmenting paths.
"""
from math import factorial, gcd, isqrt

GAPS = (2, 4, 6, 8, 10, 12)
B = {0, 2, 6, 8, 12, 18, 20, 26, 30}

def check(ok, message):
    if not ok:
        raise AssertionError(message)

def primes(n):
    return [p for p in range(2, n+1)
            if all(p % d for d in range(2, isqrt(p)+1))]

def admissible(a):
    return all(len({x % p for x in a}) < p for p in primes(len(a)))

def matching(a, g):
    """Maximum matching on disjoint paths of step g; leftmost edge is safe."""
    available = set(a)
    edges = []
    for x in sorted(a):
        if x in available and x+g in available:
            edges.append((x, x+g))
            available.remove(x)
            available.remove(x+g)
    return edges

def wheel_check():
    r = [x for x in range(210) if gcd(x, 210) == 1]
    edges = [(x, g) for x in r for g in (2, 4, 8)
             if (x+g) % 210 in r]
    owner = {}
    def augment(e, seen):
        x, g = e
        for y in (x, (x+g) % 210):
            if y in seen:
                continue
            seen.add(y)
            if y not in owner or augment(owner[y], seen):
                owner[y] = e
                return True
        return False
    for e in edges:
        check(augment(e, set()), ("wheel routing failure", e))
    check(len(edges) == 45 and len(owner) == 45 and len(r) == 48,
          ("wheel cardinalities", len(edges), len(owner), len(r)))
    check(set(owner.values()) == set(edges), "unrouted edge")
    return len(edges)

check(admissible(B), "block is not admissible")
check(len(B) == 9, "block cardinality")
check(min(len(matching(B, g)) for g in GAPS) == 3, "block matching")
for m in range(1, 21):
    step = 210 * factorial(9*m)
    a = {step*i + x for i in range(m) for x in B}
    check(len(a) == 9*m and admissible(a), ("block union", m))
    counts = [len(matching(a, g)) for g in GAPS]
    check(min(counts) == 3*m, ("sharp matching", m, counts))
    check(sum(sum(x+g in a for x in a) for g in (2,4,8)) <= len(a),
          ("wheel capacity", m))
print("PASS", wheel_check(), "wheel edge routes; 20 factorial-spaced witnesses")
