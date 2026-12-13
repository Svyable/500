"""Binary-box wall controls: positive, falsifier, boundary. No Lean input."""
from itertools import combinations, product
from fractions import Fraction
from math import comb

def require(ok, msg):
    if not ok:
        raise ValueError(msg)

def box(x):
    return [y for y in product(range(3), repeat=len(x))
            if all(y[i] != x[i] for i in range(len(x)))]

def valid(words):
    return all(any(len(set(c)) == 3 for c in zip(*t))
               for t in combinations(words, 3))

tetra = [(a, b, (a + b) % 3, (a + 2 * b) % 3)
         for a, b in product(range(3), repeat=2)]
require(valid(tetra), "tetra trifferent")
for n, code in [(4, tetra), (1, [(0,), (1,), (2,)]), (0, [()])]:
    ambient = list(product(range(3), repeat=n))
    inc = {y: sum(all(y[i] != x[i] for i in range(n)) for x in code)
           for y in ambient}
    require(max(inc.values(), default=0) <= 2, "incidence <= 2")
    Z = sum(v == 0 for v in inc.values())
    S = sum(v == 1 for v in inc.values())
    D = sum(v == 2 for v in inc.values())
    require(S + 2 * D == len(code) * 2 ** n, "S+2D identity")
    require(Z + S + D == 3 ** n, "ambient identity")
    pair = sum(2 ** (n - sum(a != b for a, b in zip(x, z)))
               for x, z in combinations(code, 2))
    require(D == pair, "D = pair overlaps")

for n in range(5):
    ambient = list(product(range(3), repeat=n))
    for x in ambient:
        require(len(box(x)) == 2 ** n, "box card")
    for x, z in combinations(ambient, 2):
        d = sum(a != b for a, b in zip(x, z))
        require(len(set(box(x)) & set(box(z))) == 2 ** (n - d),
                "intersection card")

for n in [0, 1, 2, 5, 10, 50]:
    r = 7 * n // 50
    M = Fraction(3, 2) ** n
    Z, S, D = Fraction(3 ** n, 2), Fraction(0), Fraction(3 ** n, 2)
    require(S + 2 * D == M * 2 ** n, "wall identity 1")
    require(Z + S + D == 3 ** n, "wall identity 2")
    require(D <= M * M / 2 * 2 ** (n - r), "wall pair bound")
    require(Fraction(4) ** n <= 3 ** n * 2 ** (n - r), "delta hypothesis")
require(not (Fraction(4) ** 10 <= 3 ** 10), "boundary falsifier")
bad = [(0, 0), (0, 1), (1, 0)]
require(not valid(bad), "bad triple")
require(all((2, 2)[i] != x[i] for x in bad for i in range(2)),
        "common box point")
for n in [50, 100, 200]:
    r = 7 * n // 50
    vol = sum(comb(n, j) * 2 ** j for j in range(r + 1))
    ratio = Fraction(3 ** n * vol, 4 ** n) / Fraction(3, 2) ** (2 * n)
    require(ratio < Fraction(1, 10) ** (n // 50), "close pairs negligible")

print("PASS box-wall: incidence, identities, fractional tiling, "
      "wall at r=7n/50, boundary + negative controls")
