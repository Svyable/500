"""Exact independent checks for Uniform.md. Run with Python 3 and SymPy.

No enumeration here replaces the argument for arbitrary fields and primes.
Each check raises explicitly so python -O runs the same checks.
"""
from itertools import permutations, product
from sympy import Matrix, Poly, Rational, expand, solve, symbols


def check(condition, context):
    if not condition:
        raise AssertionError(context)


d, o, u, w, h, v, z, k = symbols("d o u w h v z k")
U, T, P, C = symbols("U T P C")


def weight(images):
    """The graph of a fixed-point-free partial injection on three sources."""
    if len(set(images)) < 3 or any(i == a for i, a in enumerate(images)):
        return 0
    internal = [(i, a) for i, a in enumerate(images) if a < 3]
    if len(internal) == 2:
        return T if all((a, i) in internal for i, a in internal) else P
    return {0: o, 1: U, 3: C}[len(internal)]


def marginal(a, b):
    # Third output ranges over the five displayed cells and n-5 other ones.
    return sum(weight((a, b, i)) for i in range(5)) - 4*weight((a, b, 5))


equations = [
    marginal(3, 4) + 2*d, marginal(1, 0) - (2-4*d),
    marginal(2, 3) + 2*d, marginal(1, 2) - (1-4*d),
]
counts = solve(equations, (U, T, P, C), dict=True)
check(counts == [{U: 2*o-d, T: 2*d-1, P: 6*o-7*d+1, C: 12*o-18*d+3}], counts)

# Calculate with three distinct synthetic outside indices so repeated stars
# receive the correct weight. Repeated internal indices have weight zero.
special = Matrix([u, w, h]) * Matrix([[v, z, k]])
normal = d*Matrix.ones(3, 3)
groups = [special, normal, normal, Matrix.eye(3)-special-2*normal]
total = 0
for tags in product(range(4), repeat=3):
    images = tuple(a if a != 3 else 3+i for i, a in enumerate(tags))
    det = Matrix([groups[a].row(i) for i, a in enumerate(tags)]).det()
    total += weight(images)*det
total = expand(total.subs(counts[0]))
formula = ((1+2*d)*o-4*d**2+(2*d**2-o)*u*v
           + (-5*d**2+2*d*o+o)*(w*z+h*k)
           + (4*d**2-2*d*o-d)*(h*z+k*w) + d**2*(v*(w+h)-u*(k+z)))
check(expand(total-formula) == 0, "three-slot formula")
print("PASS four marginals and 64 determinant terms")


def q(*args):
    return expand(total.xreplace(dict(zip((u, w, h, v, z, k), args))))


base = q(1, 1, 1, d, d, d)
check(expand(base - ((1+3*d)*o-6*d**2)) == 0, "base")
home = q(u, 1, 1, v, d, d)
away = q(1, u, 1, d, v, d)
sign = q(1, -1, 1, d, -d, d)
check(expand((1+3*d)*sign - sign.coeff(o)*base + 4*d**2*(d-1)) == 0, "sign")
f = (3*d-2)*(u*v-d)+(3*d+1)*(v-d*u)
check(expand((1+3*d)*home-home.coeff(o)*base-2*d**2*f) == 0, "home")
g = (2*d**2-2*d+1)*(u*v-d)+2*d**2*(v-d*u)
cross = -4*d + 8*d**2 + (2-4*d)*(u*v+d) - 4*d*(d**2-d*v-u*v*d+u*d**2)
check(expand(cross-2*g) == 0, "reverse order")
check(expand((3*d+1)*g-2*d**2*f-(d+1)*(u*v-d)) == 0, "elimination")
specialize = {d: -1, o: -3}
a = u*v+v+2
b = 2*u-3*v-5
check(expand(away.subs(specialize)+2*a) == 0, "away")
check(expand(f.subs(specialize)+5*a+b) == 0, "exception elimination")
check(expand(3*a+(u+1)*b-(u-1)*(2*u-1)) == 0, "roots")
check(q(1, Rational(1, 2), Rational(1, 2), -1, Rational(-4, 3),
        Rational(-4, 3)).subs(specialize) == Rational(-1, 3), "double exception")
for e in [1, -1]:
    flat = {d: 1, o: Rational(3, 2)}
    first = 2*q(u, e, 1, v, e, 1).subs(flat)
    second = -2*q(e, u, 1, e, v, 1).subs(flat)
    check(expand(first-(u*v-1-2*(1+e)*(u-v))) == 0, ("flat home", e))
    check(expand(second-(u*v-1-2*e*(u-v))) == 0, ("flat away", e))
print("PASS sign, corner, reverse, exceptional root, double exception and flat identities")

# Check every coefficient in the translated inequalities, not a cutoff scan.
p = symbols("p")
L = p/2+1
t = p/8+Rational(1, 4)
for start, margin in [
    (41, p/3*(p/3-1)-p*p/10),
    (43, t*(t-1)*(t-2)-p*p/20),
    (41, L**2/4-L-p*p/20),
    (41, 3*L**2/8-2*L-p*p/20),
]:
    coeffs = Poly(margin.subs(p, p+start), p).all_coeffs()
    check(all(c > 0 for c in coeffs), (margin, coeffs))
check(20*6*5*4 > 41**2, "p=41")
check(all(20*(2*m-2) >= m*m for m in range(7, 38)), "small range")
print("PASS all counting margins by positive coefficients and small cases")

# Directly sum the ungrouped three-slot determinant over distinct positions
# on genuine inverse matrices. No sign hypothesis is imposed here.
cases = 0
for prime in [5, 7, 11]:
    n = prime+1
    one = Matrix.ones(n, n)
    eye = Matrix.eye(n)
    for t0 in [1, 2, 3]:
        bmat = (one+t0*eye) % prime
        inv = (pow(t0, -1, prime)*eye - pow(t0*(t0+1), -1, prime)*one) % prime
        check((bmat*inv) % prime == eye, "inverse")
        for rows in permutations(range(3)):
            slots = [0, 3, 4] + [i for i in range(n) if i not in (0, 3, 4)]
            blocks = [bmat.extract(rows, [i])*inv.extract([i], rows) for i in slots]
            prod = int(inv[3, 0])
            for o0 in [0, 1, 3]:
                vals = {d: prod, o: o0}
                weights = {key: int(value.subs(vals)) for key, value in counts[0].items()}
                weights.update({o: o0, 0: 0})
                raw = 0
                for i, j, l in permutations(range(n), 3):
                    coeff = weights[weight((i, j, l))]
                    if coeff:
                        raw += coeff*Matrix([blocks[i].row(0), blocks[j].row(1),
                                             blocks[l].row(2)]).det()
                compact = q(*(bmat[r, 0] for r in rows), *(inv[0, r] for r in rows))
                check((raw-compact.subs(vals)) % prime == 0, (prime, t0, rows, o0))
                cases += 1
print("PASS", cases, "ungrouped determinant comparisons with synthetic normalized counts")
