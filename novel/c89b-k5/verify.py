"""Exact numerical cross-check. Lean checks the graphon directly at the witness."""
from fractions import Fraction as Q

# Coefficients in ascending powers of p, scaled by 512^5.
coeff = (73014444032, -45885685760, 36993761280, -6459228160,
         6585057280, -2013265920, 335544320)


def evaluate(poly, x):
    return sum(c * x**i for i, c in enumerate(poly)) / 512**5


def derivative(poly):
    return tuple(i * poly[i] for i in range(1, len(poly)))


p = Q(2959103, 4522860)
old = evaluate(coeff, Q(299, 457))
new = evaluate(coeff, p)
assert old == Q(62996970773869175491, 38208246329257435856896)
assert new == Q(1479930580034159311782759689592341997779299,
                897591605798862997810880929895110252953600000)
assert new < old
# On [0,1], the positive quadratic dominates the negative cubic.
# Bound the linear term below by its coefficient. Strong convexity then
# bounds the loss at p by f'(p)^2 / (2m).
d = derivative(coeff)
dd = derivative(d)
assert dd[1] < 0 and dd[2] > -dd[3] > 0 and dd[4] > 0
m = Q(dd[0] + dd[1], 512**5)
assert m > 0
loss = evaluate(d, p)**2 / (2*m)
print("upper bound", new)
print("gain", float(old-new))
print("remaining possible gain along this polynomial at most", float(loss))
