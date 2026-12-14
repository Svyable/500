"""Independent small-order check of the signed coefficients and triple contraction."""
from itertools import permutations, product
from math import prod, factorial
from collections import Counter


def sign(t):
    return (-1)**sum(a > b for j, b in enumerate(t) for a in t[:j])


n, p = 6, 5
indices = tuple(range(n))
perms = list(permutations(indices))
choices = [[t for t in perms if t[0] == i and all(j != t[j] for j in indices)]
           for i in indices]
masks = {t: sum(1 << (j*n + t[j]) for j in indices) for t in perms}
signs = {t: sign(t) for t in perms}
weights = Counter()


def visit(rows, used):
    if len(rows) == n:
        parity = prod(signs[t] for t in rows)*prod(signs[t] for t in zip(*rows))
        # Every choice of the second row has (n-2)! equally signed extensions
        # obtained by reordering the other noninitial rows.
        for t in rows[1:]:
            weights[t] += parity * factorial(n-2)
        return 1
    return sum(visit(rows+[t], used | masks[t]) for t in choices[len(rows)]
               if not used & masks[t])


def equal(a, b):
    if a != b:
        raise ValueError((a, b))


equal(visit([indices], masks[indices]), 9408)
M = sum(v for t, v in weights.items() if t[0] == 1)
W = sum(v for t, v in weights.items() if t[0] == 1 and t[1] == 0)
A = W*pow(M, -1, p) % p
d = (2-A)*pow(4, -1, p) % p
print("M, W, normalized A, d", M, W, A, d)
triple = Counter()
for t, v in weights.items():
    triple[t[:3]] += v
def coeff(*out):
    return triple[out]*pow(M,-1,p) % p
O,U,T,P,C = [coeff(*t) for t in [(3,4,5),(2,3,4),(2,3,0),(2,3,1),(1,2,0)]]
print("O U T P C", O,U,T,P,C)
equal((U,T,P,C), ((2*O-d)%p,(2*d-1)%p,(-2*d+3*U-T)%p,(1-4*d+2*P)%p))
print("all-ones score", ((1+3*d)*O-6*d*d)%p)

from random import Random
from sympy import Matrix, eye, zeros

def weight(t):
    inside = [x for x in t if x < 3]
    if any(a == i for i, a in enumerate(t)) or len(set(inside)) != len(inside):
        return 0
    if len(inside) == 3:
        return C
    if len(inside) == 2:
        return T if any(a < 3 and t[a] == i for i, a in enumerate(t)) else P
    return U if inside else O

for t in permutations(indices, 3):
    equal(coeff(*t), weight(tuple(min(x,3) for x in t)))

def grouped(A,B):
    X = [A[:, j]*B[j,:] for j in range(3)]
    X.append(eye(3)-sum(X,zeros(3)))
    return sum(weight(t)*Matrix.vstack(*(X[j][i,:] for i,j in enumerate(t))).det()
               for t in product(range(4),repeat=3)) % p


def direct(A,B):
    def term(t):
        # Literal three-projector volume evaluated before grouping.
        V = Matrix(3,3,lambda i,j: A[i,t[i]]*B[t[j],i])
        return coeff(*t)*V.det()
    return sum(term(t) for t in permutations(indices,3)) % p


rng = Random(476)
for trial in range(40):
    while True:
        B = Matrix(n,n,lambda i,j:rng.randrange(p))
        if B.det() % p:
            break
    Y = B.inv_mod(p)
    A, Z = B[:3,:], Y[:,:3]
    equal(direct(A,Z), grouped(A,Z))
print("120 triple weights and 40 determinant contractions passed in characteristic five.")
