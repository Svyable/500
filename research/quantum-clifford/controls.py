"""Independent rational controls for the direct Clifford decoder.

Two Pauli matrices X and Z are represented through their real Bloch
coefficients; det[(I+xX+zZ)/2] = (1-x^2-z^2)/4.
No numerical eigensolver or floating point is needed.
"""
from fractions import Fraction as F
from itertools import product

def require(b):
    if not b:
        raise AssertionError("control failed")

words = list(product((1, -1), repeat=2))
b = (F(3, 5), F(4, 5))
u = (F(7, 10), F(7, 10))

def dot(x, z):
    return sum(a*c for a,c in zip(x,z))

def vec(b, x):
    return tuple(a*c for a,c in zip(b,x))

def probability(x, y):
    return (1 + dot(vec(b,x), vec(u,y))) / 4

for x in words:
    r=vec(b,x)
    require(dot(r,r)==1)  # density state is pure
    require(sum(probability(x,y) for y in words)==1)
    require(all(probability(x,y)>=0 for y in words))
    for i in range(2):
        require(sum(x[i]*y[i]*probability(x,y) for y in words)==b[i]*u[i])
        require((1 + b[i])/2 >= F(1,2))
require(dot(u,u)==F(49,50))
require(2*F(3,4)**2==F(9,8)>1)

# Dropped norm premise gives an actual negative determinant.
b_bad=(F(3,4),F(3,4))
require((1-dot(b_bad,b_bad))/4==F(-1,32))

# The ratio test alone is unsound if division by zero returns zero:
# x and x' differ only in a zero-bias coordinate, so their states are
# identical and their bit-0 biases are opposite under every common POVM.
b_zero=(F(0),F(1))
require(vec(b_zero,(1,1))==vec(b_zero,(-1,1)))
t_bad=(F(1,10),F(1))
require(sum((t/a)**2 if a else 0 for t,a in zip(t_bad,b_zero))==1)
print("16 exact probabilities; 8 exact signed biases; purity, norm-premise and zero-coordinate controls pass")
