"""Check endpoint data directly. Compare orbits using explicit bijections."""

import ast, sys, itertools as it
from collections import Counter
from complete import info, U, P, T, D
from pathlib import Path


def require(ok):
    if not ok:
        raise ValueError("bad classification data")


def unpack(line, answer):
    M, H, u, v, w, *_ = info(line)
    z, (aa, bb, tt, rr, qq) = answer
    a = dict(zip(P, aa))
    b = dict(zip(P, bb))
    t = dict(zip(T, tt))
    r = dict(zip(T, rr))
    q = dict(zip(D, qq))
    for i in U:
        a[i, 8] = 0
        b[i, 8] = int(i in z) - w[i]
    for i, j in P:
        t[i, j, 8] = M[i, j] - a[i, j]
        r[i, j, 8] = M[i, j] - v[i, j] + w[i] + w[j] - a[i, j] - b[i, j]
    for key in T:
        q[key + (8,)] = H[key]
    co = {(i,): 1 for i in range(9)}
    co.update({s: -1 - a[s] for s in a})
    co.update({s: t[s] + sum(a[d] for d in it.combinations(s, 2)) for s in t})
    co.update({s: -q[s] for s in q if q[s]})
    return {s: x for s, x in co.items() if x}


def bit(s):
    return sum(1 << i for i in s)


def profile(co):
    c = [(bit(a), w) for a, w in co.items()]
    f = [sum(w for a, w in c if a & x == a) for x in range(512)]
    require(set(f) == {0, 1} and f[0] == 0 and all(f[1 << i] for i in range(9)))
    support = sum(len(a) == 4 for a in co)
    require(support <= 27)
    ones = sum(sum(f[x] != f[x ^ (1 << i)] for i in range(9)) == 1 for x in range(512))
    return support, sum(f), ones


def orbit(a, b):
    def key(c, i):
        return tuple(
            sum(i in s and len(s) == d and c[s] == w for s in c)
            for w in [-1, 1]
            for d in [3, 4]
        )

    def blocks(c):
        v = {}
        for i in range(9):
            v.setdefault(key(c, i), []).append(i)
        return v

    x = blocks(a)
    y = blocks(b)
    if set(x) != set(y) or any(len(x[k]) != len(y[k]) for k in x):
        return
    for parts in it.product(*(it.permutations(y[k]) for k in x)):
        p = dict(zip(it.chain(*x.values()), it.chain(*parts)))
        if all(
            b.get(tuple(sorted(p[i] for i in s))) == v for s, v in a.items()
        ) and len(a) == len(b):
            yield tuple(p[i] for i in range(9))


stars = Path(sys.argv[1]).read_text().splitlines()
checked = set()
reps = {}
count = 0
for line in Path(sys.argv[2]).read_text().splitlines():
    n, status, sec, results = line.split(maxsplit=3)
    i = int(n)
    require(i not in checked)
    checked.add(i)
    answers = ast.literal_eval(results)
    require(status == ("OPTIMAL" if answers else "INFEASIBLE"))
    for result in answers:
        count += 1
        co = unpack(stars[i], result)
        key = profile(co)
        require(next(orbit(co, reps.setdefault(key, co)), None) is not None)
require(checked == set(range(len(stars))))
print("Patterns", len(checked), "completions", count)
for key, co in sorted(reps.items()):
    aut = sum(1 for _ in orbit(co, co))
    print(
        "Support, weight, one-sensitive inputs",
        key,
        "automorphisms",
        aut,
        "labeled",
        362880 // aut,
    )
require(set(reps) == {(27, 224, 29), (27, 224, 30), (27, 224, 33), (27, 288, 72)})
require(len(stars) == 1753 and count == 29)
