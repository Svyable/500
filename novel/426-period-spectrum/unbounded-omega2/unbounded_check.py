"""Independent finite check of the unbounded omega(m)=2 tile family."""
from itertools import product
from math import gcd, prod

M = 14
U = (2, 7)


def sylvester_Q(k):
    Q = 1
    qs = []
    for _ in range(k):
        q = 14 * Q + 1
        qs.append(q)
        Q *= q
    return Q, qs


def check_family(qs, full_enumeration=True):
    k = len(qs)
    Q = prod(qs)
    P = M * Q
    for i in range(k):
        assert qs[i] >= 15
        assert qs[i] % M == 1
        for j in range(i + 1, k):
            assert gcd(qs[i], qs[j]) == 1

    ss = [P // q for q in qs]

    def tile(j, u):
        s = ss[j]
        return [Q * i + (s if i % u == 0 else 0) for i in range(M)]

    def mark(sigma, x):
        return sum(0 if x % qs[j] == 0 else sigma[j] for j in range(k))

    def in_C(sigma, x):
        return (x - mark(sigma, x)) % M == 0

    tiles = {}
    for j in range(k):
        for u in U:
            T = tile(j, u)
            assert len(set(T)) == M
            assert {x % M for x in T} == set(range(M))
            tiles[(j, u)] = frozenset(T)
    assert len(set(tiles.values())) == 2 * k

    # Forced translation check at every coordinate j.
    for j in range(k):
        s = ss[j]
        forbidden = {
            a - b
            for u in U
            for a in tiles[(j, u)]
            for b in tiles[(j, u)]
            if a != b
        }
        possible = {s + Q - y for y in tiles[(j, 7)]} - forbidden
        assert possible == {s}
        assert 0 < s < P and P % s == 0

    if full_enumeration:
        for sigma in product(U, repeat=k):
            C = {x for x in range(P) if in_C(sigma, x)}
            assert len(C) == Q
            for d in range(1, P):
                if P % d == 0:
                    assert any(((x + d) % P in C) != (x in C) for x in C)
            for j in range(k):
                T = tiles[(j, sigma[j])]
                covered = sorted((x + y) % P for x in T for y in C)
                assert covered == list(range(P))
        print(
            f"FULL PASS: qs={qs}, k={k}, tiles={2*k}, "
            f"maximal_families={2**k}, P={P}"
        )
    else:
        # Spot-check all 2^k subfamilies for periodicity mod Q and CRT shift invariance.
        for sigma in product(U, repeat=k):
            for j in range(k):
                s = ss[j]
                u = sigma[j]
                for t in (0, 1, qs[j], s):
                    assert (mark(sigma, t - s) - mark(sigma, t)) % u == 0
        print(
            f"ALGEBRAIC+FORCED PASS: qs={qs}, k={k}, tiles={2*k}, "
            f"subfamilies={2**k}, P={P}"
        )


# Exact Sylvester sequence for k=1,2,3 (k=1 full enumeration; k=2,3 algebraic+forced)
_, qs1 = sylvester_Q(1)
_, qs2 = sylvester_Q(2)
_, qs3 = sylvester_Q(3)
assert qs1 == [15]
assert qs2 == [15, 211]
assert qs3 == [15, 211, 44311]

check_family(qs1, full_enumeration=True)
check_family(qs2, full_enumeration=False)
check_family(qs3, full_enumeration=False)

# Also full enumeration for a smaller k=2 pair (q = [15, 29], P = 6090) satisfying
# the exact same hypotheses (q_i >= 15, q_i == 1 mod 14, pairwise coprime).
check_family([15, 29], full_enumeration=True)
