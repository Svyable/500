"""Independent checks for FourSharp.md. Requires only the Python standard library."""

from collections import Counter
from itertools import permutations, product
from math import prod


def require(condition, message):
    if not condition:
        raise ValueError(message)


I = tuple(range(4))
PERMS = tuple(permutations(I))
DER = tuple(p for p in PERMS if all(j != p[j] for j in I))


def sign(p):
    return (-1) ** sum(x > y for i, x in enumerate(p) for y in p[i + 1:])


def coefficients():
    """Evaluate the determinant coefficients before restricting to bijections."""
    require(len(DER) == 9, "derangement count")
    signs = {p: sign(p) for p in PERMS}
    totals = Counter()
    for f in product(I, repeat=4):
        terms = []
        for u in PERMS:
            for v in PERMS:
                w = signs[u] * signs[v]
                for col in zip(I, f, u, v):
                    w *= signs.get(col, 0)
                    if not w:
                        break
                if w:
                    terms.append(w)
        if f not in DER:
            require(not terms, ("unexpected survivor", f))
            continue
        paired = all(f[f[i]] == i for i in I)
        require(terms == ([1] * 4 if paired else [-1] * 2), ("coefficient", f, terms))
        require(sum(terms) % 3 == 1, ("residue", f))
        totals[sum(terms)] += 1
    require(totals == {4: 3, -2: 6}, totals)

    n = 0
    for i, j in permutations(I, 2):
        for u, v in permutations(I, 2):
            w = sum(sign(f) for f in DER if f[i] == u and f[j] == v)
            require((w + (u == j) + (v == i)) % 3 == 0, ("two marks", i, j, u, v))
            n += 1
    require(n == 144, "two-mark count")
    print("PASS 256 assignments, 9 derangements, 144 signed two-mark identities")


def degree(E, x, i):
    edges = [[int((E[x][j] + E[y][i]) % 3 != 0) for j in I if j != i]
             for y in I if y != x]
    return max(sum(row) for row in edges + list(zip(*edges)))


def as_tuple(E):
    return tuple(tuple(r) for r in E)


def capacities():
    """Nine free entries determine the other seven by the row and column sums."""
    stars = {tuple(tuple(1 if x == X or i == t else 2 for i in I) for x in I)
             for X in I for t in I}
    counts = Counter()
    survivors = set()
    for a in product(range(3), repeat=9):
        E = [list(a[i:i + 3]) for i in (0, 3, 6)]
        for row in E:
            row.append((1 - sum(row)) % 3)
        E.append([(1 - sum(col)) % 3 for col in zip(*E)])
        require(all(sum(r) % 3 == 1 for r in E + list(zip(*E))), E)
        k = [[degree(E, x, i) for i in I] for x in I]
        bound = max(sum(r) for r in k + list(zip(*k)))
        counts[bound] += 1
        if bound <= 8:
            survivors.add(as_tuple(E))
    require(sum(counts.values()) == 19683, counts)
    require(len(stars) == 16 and survivors == stars, survivors ^ stars)
    require(counts[6] == 16, counts)
    print("PASS 19683 projected matrices, exactly 16 stars below nine")
    print("Maximum line-sum frequencies", dict(sorted(counts.items())))


class Poly(dict):
    """Sparse polynomial over Z. A sorted string records each monomial."""

    def __init__(self, x):
        if isinstance(x, int):
            x = {"": x}
        if isinstance(x, str):
            x = {x: 1}
        super().__init__((m, c) for m, c in x.items() if c)

    def __add__(self, other):
        ans = Poly(self)
        for m, c in Poly(other).items():
            ans[m] = ans.get(m, 0) + c
        return Poly(ans)

    __radd__ = __add__

    def __mul__(self, other):
        ans = Counter()
        for m, c in self.items():
            for n, d in Poly(other).items():
                ans["".join(sorted(m + n))] += c * d
        return Poly(ans)

    __rmul__ = __mul__

    def __neg__(self):
        return self * (-1)

    def __sub__(self, other):
        return self + (-other)

    def __rsub__(self, other):
        return other + (-self)


def det(M):
    return sum(sign(p) * prod(M[i][j] for i, j in enumerate(p))
               for p in permutations(range(len(M))))


def polynomial():
    a, b, d, e = map(Poly, "abde")
    c, f = -1 - a - b, -1 - d - e
    g, h, i = -1 - a - d, -1 - b - e, 1 + a + b + d + e
    B = [[1, 1, 1, 1], [1, a, b, c], [1, d, e, f], [1, g, h, i]]
    C11 = det([[B[u][v] for v in (0, 2, 3)] for u in (0, 2, 3)])
    R = a * C11 + det(B)
    P = sum(x*y + x*z + y*z - x*y*z for _, x, y, z in B[1:])
    r = (1, 0, 2, 3)
    F = sum(prod(B[r[j]][q[j]] for j in I) for q in DER)
    require(F == a*f*h + a*f + a*h + b*d + b*f*g + b*g + c*d*h + c*d + c*g,
            "unsigned score expansion")
    T = a*a + 2*a*b + 2*a*d + 7*a*e + 4*a + b*b - 4*b*d + b*e + d*d + d*e + e*e + 3*e
    require(F + 1 + R + P == -3*T, F + 1 + R + P + 3*T)
    orbit = set()
    for slots in PERMS:
        for labels in PERMS:
            if slots[0] == labels[0] == 0:
                orbit.add(tuple(labels[r[slots[j]]] for j in I))
    require(orbit == {p for p in PERMS if p[0] != 0}, "moving orbit")
    print("PASS integer polynomial identity and orbit of 18 moving placements")


if __name__ == "__main__":
    coefficients()
    capacities()
    polynomial()
