"""Run with Python 3 and SymPy. Exact formal polynomial checks, no random testing."""
from itertools import combinations, permutations
from sympy import Matrix, symbols, ones, prod, cancel, factorint, resultant

t,b,u,O = symbols("t b u O")
A = 2 - 4*t
U = 2*O - t
P = A - 1 + 3*U
T = -A
H = 2*t**2 - 2*t + 1

def check(v):
    if cancel(v) != 0:
        raise ArithmeticError(v)

def wt(d):
    if any(i == j for i,j in d.items()):
        return 0
    if not d:
        return O
    if len(d) == 1:
        return U
    return T if set(d) == set(d.values()) else P

def moment(cols):
    B, Y = ones(3), t*ones(3)
    for i in cols:
        B[0,i], Y[i,0] = b,u
    check(Y.det())
    score = O
    for m in (1,2):
        for a in combinations(range(3),m):
            for r in permutations(range(3),m):
                d = dict(zip(a,r))
                coeff = sum((-1)**(m-l)*wt({k:d[k] for k in h})
                            for l in range(m+1) for h in combinations(a,l))
                score += coeff*prod(B[k,d[k]] for k in a)*Y.extract(r,a).det()
    return score

check(moment([]) - ((1+3*t)*O-6*t*t))
def reduced(cols):
    return moment(cols).subs(O,6*t*t/(1+3*t))

D = Matrix([[2*t**3,-2*t**2,-H],
            [3*t**3+t**2,3*t**2-2*t-1,-3*t**2+2*t],
            [3*t**3-3*t**2,3*t**2+1,1-3*t**2]])
d = D*Matrix([b-1,u-t,b*u-t])
pair = -4*t*(1-2*t)+A*(b*u+t)-4*t*(t*t-b*u*t-t*u+t*t*b)
check(pair+2*d[0])
check((1+3*t)*reduced([0])+2*t*d[1])
for i in (1,2):
    check((1+3*t)*reduced([i])+t*d[2])
check((1+3*t)*(reduced([1,2])-2*reduced([1]))-2*t*(t-1)*(b-1)*(u-t))
R = 36*t**4-36*t**3+10*t**2+3*t-1
check(D.det()+2*t*t*R)
X,Z,V = D.adjugate()[:,0]
check(X-(9*t*t-4*t-1))
check(Z-t*t*(18*t*t-9*t-1))
check(V-2*t*t*(3*t-1)*(3*t+1))
F = (V+(1-t)*X)*(t*V+(1-t)*Z)-V**2
for g in (H,1-t,X,Z,V,F):
    res = abs(int(resultant(R,g,t)))
    if not res or max(factorint(res)) > 313:
        raise ArithmeticError(g)
    print(factorint(res))
print("PASS: two and three marks, two defects, determinant, minors and resultants")
