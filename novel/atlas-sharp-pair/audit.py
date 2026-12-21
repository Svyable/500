"""Rebuild matching constraints from unlabeled graph orbits with both label averages.
Run from this directory with Python 3.10+ and assertions enabled.
"""
if not __debug__:
    raise RuntimeError("Assertions required")
import itertools as it, collections as c
from pathlib import Path
from fractions import Fraction
from math import factorial
import re

def audit(n):
    R = range(n)
    P = list(it.permutations(R))
    V = range(1, 2 ** n)

    def rename(g, p):
        return tuple(sorted((sum((1 << p[i] for i in R if a >> i & 1)) for a in g)))
    seen = set()
    gs = []
    for g in it.combinations_with_replacement(V, n):
        if g in seen:
            continue
        seen.update((rename(g, p) for p in P))
        if any((all((a >> i & 1 for a, i in zip(g, p))) for p in P)):
            gs.append(g)
    eq = {}
    I = {None: 0}

    # Each history stores column incidence strings, occupied bits and earlier splits.
    def rec(g, h=(0,) * n, u=0, k=None):
        if not g:
            return c.Counter({I[k]: -u.bit_count()})
        t = tuple((2 * a + (g[0] >> i & 1) for i, a in enumerate(h)))
        opt = {a: i for i, a in enumerate(t) if a % 2 and (not u >> i & 1)}
        if len(opt) < 2:
            return rec(g[1:], t, u | sum((1 << i for i in opt.values())), k)
        b = (k, tuple(sorted(((a, u >> i & 1) for i, a in enumerate(t)))))
        r = c.Counter()
        eq[b] = {I[k]: -1}
        for a, i in opt.items():
            j = (b, a)
            eq[b][I.setdefault(j, len(I))] = 1
            r.update(rec(g[1:], t, u | 1 << i, j))
        return r
    ub = []
    for g in gs:
        r = c.Counter()
        for q in P:
            gg = rename(g, q)
            for p in P:
                r.update(rec(tuple((gg[i] for i in p))))
        ub.append(r)
    body = Path('Matching.lean').read_text().split('namespace Game' + str(n) + '\n')[1].split('end Game' + str(n))[0]
    x = {int(i): int(v) for i, v in re.findall('x(\\d+) := (\\d+)', body)}
    hard = {(1, 3, 7): 1} if n == 3 else {(1, 3, 5, 15): 1, (1, 3, 6, 15): 2}
    q = Fraction(5, 6) if n == 3 else Fraction(2837, 3456)
    fac = n * factorial(n) ** 2
    # Upper bound on the original game before payoff simplification.
    pay = [sum((-hard.get(g, 0) * v[i] for g, v in zip(gs, ub))) for i in range(len(I))]
    for r in reversed(list(eq.values())):
        p, *cs = r
        pay[p] += max((pay[i] for i in cs))
    assert pay[0] == q * sum(hard.values()) * fac
    # Move the common sibling payoff to the parent and remove empty splits.
    for b, r in reversed(list(eq.items())):
        p, *cs = r
        for v in ub:
            t = max((v.get(i, 0) for i in cs))
            if t:
                v[p] += t
                for i in cs:
                    v[i] -= t
        if not any((v[i] for i in cs for v in ub)):
            del eq[b]

    def var(i):
        return f'p.x{i}'

    def reward(r):
        return ' + '.join((f'{-v} * {var(i)}' for i, v in sorted(r.items()) if v))
    assert set(x) == {0} | {i for r in eq.values() for i in list(r)[1:]}
    assert all(next(iter(r)) in x for r in eq.values())
    legal = [var(p) + ' = ' + ' + '.join(map(var, kids)) for p, *kids in eq.values()]
    wins = [f'a * {fac} * p.x0 ≤ b * ({reward(r)})' for r in ub]
    for k, items, notes in [('Legal', legal, eq.keys()), ('Guarantee', wins, gs)]:
        expected = '\n'.join(('  ' + s + (' ∧' if i < len(items) - 1 else '') + ' -- ' + str(t) for i, (s, t) in enumerate(zip(items, notes))))
        assert body.split('def ' + k)[1].split(':=\n')[1].split('\n\n')[0] == expected
    assert x[0] > 0 and all((x[p] == sum((x[i] for i in ch)) for p, *ch in eq.values()))
    assert min((sum((-v * x[i] for i, v in r.items() if v)) for r in ub)) == x[0] * q * fac
    print(n, len(gs), len(eq), q)
if __name__ == '__main__':
    audit(3)
    audit(4)
