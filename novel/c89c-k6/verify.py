"""Read count.cpp's histogram on stdin. All tests use exact arithmetic."""
from decimal import Decimal, localcontext
from fractions import Fraction as F
from pathlib import Path
import sys


def require(test, message):
    if not test:
        raise ValueError(message)


blue, red = [list(map(int, line.split())) for line in sys.stdin]
require(blue == [568560975872, 321336115200, 58148782080, 4411883520,
                 1462763520, 65667072, 86507520, 0, 1966080, 1310720] + [0]*6,
        "blue counts")
require(red == [704202670080, 321878753280, 73822371840, 11725701120,
                165150720] + [0]*11, "red counts")


def cost(q):
    return sum(red[k]*q**k + blue[k]*(1-q)**k for k in range(10))


def derivative(q):
    return sum(k*(red[k]*q**(k-1) - blue[k]*(1-q)**(k-1)) for k in range(1, 10))


# The unnormalized polynomial has second derivative at least 2*mu.
mu = red[2] + blue[2]
a, b = 1602777017, 3696014295
c, d = 1219021375, 2811071272
q, other = F(a, b), F(c, d)
original = F(183, 422)
value = cost(q) / 2**55
du = F(164822746211390042296618987193, 3645876183002948623203822745944064)
require(cost(original) / 2**55 == du, "Du control")
require(cost(F(49, 113)) / 2**55 == F(291642684592835492281149,
                                      6451130939727446197512699904), "Parmar control")
require(value == F(9996267361001068989572925876918853578414226419409277501088423789245276102593167978924050443,
                   221117254311877257352743553063306630509300900026438909127127584665216285621609556659404800000000),
        "candidate density")
require(value * 2**14 < F(740687762935215567873273, 10**24), "rounded bound")
require((du-value)*2**14 > F(48776, 10**18), "gain")
require(c*b-a*d == 1 and max(b, d) < 2**32 <= b+d, "Farey gap")
require(derivative(q) < 0 < derivative(other) and cost(q) < cost(other), "unique best endpoint")
require(derivative(q)**2 / (4*mu*2**41) < F(221, 10**45), "continuous gap")
lo = F(43365011308756315294660538927963841758465082378509, 10**50)
hi = lo + F(1, 10**50)
require(q < lo < hi < other and derivative(lo) < 0 < derivative(hi), "stationary bracket")

# Check that the two histograms give precisely the Lean input polynomial.
# The half-line identities in Lean are checked there by normalization.
parts = []
for k in range(10):
    if not k:
        atom = str(red[0]+blue[0])
    elif not red[k]:
        atom = f"{blue[k]}*y^{k}"
    else:
        atom = f"({red[k]}*x^{k} + {blue[k]}*y^{k})"
    parts.append(atom + (f"*(x+y)^{9-k}" if k < 9 else ""))
source = Path(__file__).with_name("Bound.lean").read_text()
body = source.split("def cost (x y : Nat) : Nat :=", 1)[1].split("def candidate", 1)[0]
require(body.strip() == " +\n  ".join(parts), "Lean cost polynomial")
require(f"def candidate : Nat := cost {a} {b-a}" in source, "Lean parameter")

with localcontext() as ctx:
    ctx.prec = 50
    print("Probability", q)
    print("Exact density", value)
    print("Density in random-coloring units", Decimal(value.numerator*2**14)/value.denominator)
    print("Normalized gain", Decimal((du-value).numerator*2**14)/(du-value).denominator)
    print("Unique minimizing real probability strictly between", lo, "and", hi)
    print("PASS")
