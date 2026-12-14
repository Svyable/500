from sympy import Matrix, Rational, Poly, cancel, symbols, ones
from itertools import product
from check_raw import table, det
d,o,a,b,c,x,y,z,p = symbols("d o a b c x y z p")
def agree(h):
    if cancel(h) != 0:
        raise ArithmeticError(h)

single = 2*o-d
A = 2-4*d
path = A-1+3*single
weights = table(o,single,2*d-1,path,A-1+2*path)
F = Matrix([a,b,c])*Matrix([[x,y,z]])
G = d*ones(3)
M = [k.tolist() for k in (F,G,G,Matrix.eye(3)-F-2*G)]
q = sum(weights[i][j][k]*det(M[i][0],M[j][1],M[k][2])
        for i,j,k in product(range(4),repeat=3))
agree(q-((1+2*d)*o-4*d**2+(2*d**2-o)*a*x+
    (-5*d**2+2*d*o+o)*(b*y+c*z)+(4*d**2-2*d*o-d)*(c*y+z*b)
    +d**2*(x*(b+c)-a*(z+y))))
agree(q.subs({a:1,b:1,c:1,x:d,y:d,z:d})-((1+3*d)*o-6*d*d))
def test(A,B,C,X,Y,Z):
    return q.subs({o:6*d*d/(1+3*d)}).subs(
        {a:A,b:B,c:C,x:X,y:Y,z:Z}, simultaneous=True)
for e in (1,-1):
    r = test(a,e,1,x,d*e,d).subs(d,1)
    s = test(e,a,1,d*e,x,d).subs(d,1)
    agree(2*r-(a*x-1-(4 if e==1 else 0)*(a-x)))
    agree(2*s+(a*x-1-2*e*(a-x)))
agree((1+3*d)*test(1,-1,1,d,-d,d)+4*d*d*(d-1))
agree(test(1,Rational(1,2),Rational(1,2),-1,Rational(-4,3),Rational(-4,3)).subs(d,-1)+Rational(1,3))
L = 1+4*p/7
for expr,start in [(2*p/5*(2*p/5-1)-p*p/7,29),
                   (L*(L/4-1)*(L/4-2)-p*p/14,29),
                   (3*L*L/8-2*L-p*p/14,29),
                   (L*L/4-L-p*p/14,37)]:
    if min(Poly(expr.subs(p,p+start),p).all_coeffs()) <= 0:
        raise ArithmeticError(expr)
for n,l in [(29,18),(31,19)]:
    if 14*(l*l-4*l)<=4*n*n:
        raise ArithmeticError(n)
print("PASS: grouped test, both sign cases, two defects and all anchor margins")
