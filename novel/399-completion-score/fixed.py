"""Exact witnesses for the fixed-pair-test obstruction. See FIXED-TESTS.md."""

from fractions import Fraction as Q
from math import prod

from barrier import lower, tables
from verify import N, require

U = Q(2709071697, 10**9)
G = Q(1162583219, 10**9)


def coefficients(n):
    """The 2-state pair and 4-state triple polynomials use a fixed first row."""
    return {k[:-1]: Q(v, N ** (n // 2)) for k, v in tables[n].items()}


def tilt(weights):
    raw = {beta: c * prod(x ** r for x, r in zip(weights, beta))
           for beta, c in coefficients(len(weights)).items()}
    total = sum(raw.values())
    return {beta: v / total for beta, v in raw.items()}


def avg(q, i):
    return sum(p * beta[i] for beta, p in q.items()) / 14


def pair(target):
    """Bracket the desired mismatch fraction, then mix to get exact equality."""
    scale = 10**12
    lo, hi = 0, scale
    while hi - lo > 1:
        mid = (lo + hi) // 2
        if avg(tilt([scale, mid]), 1) <= target:
            lo = mid
        else:
            hi = mid
    q = tilt([scale, lo])
    r = tilt([scale, hi])
    mix = (target - avg(q, 1)) / (avg(r, 1) - avg(q, 1))
    require(0 <= mix <= 1, 'tilt did not bracket target')
    return {k: (1 - mix) * v + mix * r[k] for k, v in q.items()}


def certify(q, r2, u0):
    """Match slot totals and bound the type exponent at both endpoints."""
    n = len(r2)
    h = tuple(avg(q, i) for i in range(n))
    r3 = tuple((U * z - 2 * (3 - U) * a) / (3 * (U - 2)) for z, a in zip(h, r2))
    for r in (list(q.values()), h, r2, r3):
        require(min(r) > 0 and sum(r) == 1, 'probability vector')
    # Uniform reserves for adaptive exposure, including the worst projection.
    if n == 2:
        require(min(q.values()) > Q(2, 10**6), 'pair block reserve')
    else:
        require(min(h) > Q(6, 100), 'triple slot reserve')
    coeff = coefficients(n)
    require(q.keys() == coeff.keys() and len(q) == (15 if n == 2 else 680),
            'incomplete support')
    c = [Q(1 if i == 0 else 8, 9 if n == 2 else 81) for i in range(n)]
    local = sum(a * lower(coeff[k] / a) for k, a in q.items()) / 14
    slots = sum(x * lower(x) for x in h)

    def var(d, r):
        return sum(a * lower(ci ** (1 - d) / a) for a, ci in zip(r, c))

    def gap(u, a, b):
        require(all(2 * (3-u) * x + 3 * (u-2) * y == u * z
                    for x, y, z in zip(a, b, h)), 'slot balance')
        return (u * (local + slots) + (3-u) * var(2, a) + (u-2) * var(3, b)
                + (4 if n == 2 else 8) * lower(G))

    bounds = [gap(U, r2, r3), gap(u0, h, h)]
    print('states', n, 'lower gaps in units 1e-9', *[int(b * 10**9) for b in bounds])
    require(min(bounds) > Q(3, 10**9), 'insufficient rate margin')
    return r2, r3, h


def match_projection(triple, i, u0, build=pair):
    # B_i is the state in which the selected two rows agree, but the third differs.
    dist = [1 - r[0] - r[i] for r in triple]
    pr = certify(build(dist[2]), (1-dist[0], dist[0]), Q(u0))
    require(dist == [r[1] for r in pr], 'pair projection mismatch')
    print('matched', i)


def triple_witnesses():
    yield 2, certify(tilt([10**12] + [714394468542]*3),
                     tuple(Q(x, 10**12) for x in [57104900569] + [314298366477]*3), Q(2))
    yield 3, certify(tilt([10**12, 939752879512, 476973463079, 476973463079]),
                     tuple(Q(x, 10**12) for x in [65158898838, 486766339888, 224037380637, 224037380637]), Q(3))


if __name__ == '__main__':
    require(10**6 * N**2 * (20 * 8)**14 < 2**200, 'per-block comparison')
    require(4 * lower(Q(1162585, 10**6) / G) > Q(6, 10**6), 'second rate')
    print('adaptive block comparison and rate increment verified')
    for endpoint, triple in triple_witnesses():
        for i in (1, 2, 3):
            match_projection(triple, i, endpoint)
