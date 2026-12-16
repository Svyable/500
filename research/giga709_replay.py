"""Exact deterministic test: literal vs prime-tag decomposition for finite windows."""
from collections import defaultdict
from math import isqrt
from random import Random

def rank(labels, targets):
    edges = {a: [y for y in targets if y % a == 0] for a in labels}
    owner = {}
    def augment(a, seen):
        for y in edges[a]:
            if y not in seen:
                seen.add(y)
                if y not in owner or augment(owner[y], seen):
                    owner[y] = a
                    return True
        return False
    return sum(augment(a, set()) for a in labels)

def prime(q):
    return q >= 2 and all(q % j for j in range(2, isqrt(q)+1))

rng = Random(709710)
cases = 0
for T in range(1, 29):
    for s in range(1, T+1):
        ps = [q for q in range(2,T+1) if prime(q) and s*q > T and q*q > T]
        def tag(a):
            qs = [q for q in ps if a % q == 0]
            assert len(qs) <= 1
            return qs[0] if qs else 1
        for x in range(T):
            Y = range(x+1,T+1)
            for k in range(4):
                A = [a for a in range(s,T+1) if k == 0 or rng.randrange(4) < k]
                left, right = defaultdict(list), defaultdict(list)
                for a in A:
                    left[tag(a)].append(a // tag(a))
                for y in Y:
                    right[tag(y)].append(y // tag(y))
                assert rank(A, Y) == sum(rank(aa,right[q]) for q,aa in left.items())
                cases += 1

# At equality the strict cutoff really can fail: label 2, target 6, prime 3.
assert 6 % 2 == 0 and 6 % 3 == 0 and 2 % 3 != 0
# Finiteness of the right endpoint is essential: far shifts can leave no eligible q.
print(f"{cases:,} literal-versus-decomposed matching ranks agree.")
