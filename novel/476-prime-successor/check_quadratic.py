"""Run with Python 3 and SymPy. Exact formal polynomial checks, no random testing."""
from itertools import combinations, permutations
from sympy import Matrix, symbols, ones, prod, cancel, Rational

t,b,u,O = symbols("t b u O")
A = 2 - 4*t
U = 2*O - t
P = A - 1 + 3*U
T = 2*t-1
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
            [3*t*t+t,-3*t-1,2-3*t],
            [3*t**3+2*t*t-t,-3*t*t-1,t-3*t*t]])
d = D*Matrix([b-1,u-t,b*u-t])
pair = -4*t*(1-2*t)+A*(b*u+t)-4*t*(t*t-b*u*t-t*u+t*t*b)
check(pair+2*d[0])
check((1+3*t)*reduced([0])+2*t*t*d[1])
for i in (1,2):
    check((1+3*t)*reduced([i])-t*d[2])
check(-2*T-A)
check(2*U-4*O+2*t)
check(T+P-3*U+2*t)
check(P-3*U-(A-1))
check(D.det()+2*t*(t-1)*(t+1))
X,Z,V = D.adjugate()[:,0]
check(X-2*(3*t*t-2*t+1))
check(Z-2*t*(3*t-1))
check(V-2*t*(t-1)*(3*t+1))
for value, expected in [(1,(4,4,0)),(-1,(12,8,-8))]:
    for g,r in zip((X,Z,V),expected):
        check(g.subs(t,value)-r)
h = Rational(-1,24)
check((1+12*h)*(-1+8*h)-(-1-8*h))
check(reduced([1,2]).subs({t:-1,b:1+12*h,u:-1+8*h})+Rational(1,3))
print("PASS: four Latin marginals, two and three marks, determinant, exceptional pair and two defects")
