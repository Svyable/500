"""Check the corner elimination over Z. Requires SymPy. No Lean dependency."""
from itertools import product
from sympy import Matrix, symbols, eye, ones, zeros, expand

d, O, b, y = symbols("d O b y")
U = 2*O-d
T = 2*d-1
P = -2*d+3*U-T
C = 1-4*d+2*P


def check(expr):
    if expand(expr) != 0:
        raise ValueError(expand(expr))


def weight(out):
    # Independent of the hard-coded table in Classes.lean.
    # Each star (3) is a fresh external target.
    inner = [a for a in out if a != 3]
    if len(set(inner)) != len(inner) or any(i == a for i, a in enumerate(out)):
        return 0
    if len(inner) == 3:
        return C
    if len(inner) == 2:
        return T if any(a < 3 and out[a] == i for i, a in enumerate(out)) else P
    return U if inner else O


def verify_marginals():
    # One or two outside targets can already be occupied.
    for i, j in product(range(4), repeat=2):
        unused = -2 - [i, j].count(3)
        total = sum(weight((i, j, k)) for k in range(3)) + unused*weight((i, j, 3))
        if i == 0 or j == 1 or i == j != 3:
            expected = 0
        elif (i, j) == (1, 0):
            expected = 2-4*d
        elif i == 1 or j == 0:
            expected = 1-4*d
        else:
            expected = -2*d
        check(total-expected)


def packet(A, B):
    x = [A[:, j]*B[j, :] for j in range(3)]
    x.append(eye(3)-sum(x, zeros(3)))
    total = 0
    for out in product(range(4), repeat=3):
        c = weight(out)
        if c != 0:
            total += c*Matrix.vstack(*(x[j][i, :] for i, j in enumerate(out))).det()
    return expand(total)


verify_marginals()
check(packet(ones(3), d*ones(3)) - ((1+3*d)*O-6*d**2))
F = -3*b*d**2+3*b*d*y-b*d-2*b*y-3*d**2+3*d*y+2*d+y
G = -3*b*d**3+3*b*d**2*y-2*b*d**2-b*d*y+b*d-3*d**3+3*d**2*y+3*d**2-2*d+y
R = -2*b*d**3+2*b*d**2*y-2*b*d*y+b*y-2*d**3+2*d**2*y+2*d**2-d
for i, j in product(range(3), repeat=2):
    A, B = ones(3), d*ones(3)
    A[i, j], B[j, i] = b, y
    score = packet(A, B)
    constant, slope = score.subs(O, 0), score.coeff(O)
    check(score-constant-O*slope)
    check((1+3*d)*constant+6*d**2*slope - (2*d**2*F if i == j else -d*G))
c = -4*d
check(c-2*c*d+(c+2)*(b*y+d)+c*(d*d-y*d-b*y*d+b*d*d)-2*R)
check(-2*d*d*F + (3*d+1)*R - (d+1)*(b*y-d))
t = b*y+y+2
u = 2*b-3*y-5
check(G.subs(d,-1)-4*t)
check(-F.subs(d,-1)-5*t-u)
check(2*t-y*u-(y+1)*(3*y+4))
print("All two-mark marginals, nine corners, reverse mask and eliminations passed.")
