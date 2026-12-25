from fractions import Fraction as F
from math import sqrt, sin, cos, pi, acos
# Exact arithmetic in Q(sqrt(33)).
def add(x,y):return(x[0]+y[0],x[1]+y[1])
def neg(x):return(-x[0],-x[1])
def sub(x,y):return add(x,neg(y))
def mul(x,y):return(x[0]*y[0]+33*x[1]*y[1],x[0]*y[1]+x[1]*y[0])
def q(a):return(F(a),F(0))
def sq(x):return mul(x,x)
def pos(x):
    a,b=x
    if a>=0 and b>=0:return True
    if a<=0 and b<=0:return a==b==0
    return a*a>=33*b*b if a>0 else 33*b*b>=a*a
def P(x):return mul(sub(q(1),sq(x)),sq(add(q(1),mul(q(2),x))))
def need(b,w):
    if not b:raise RuntimeError(w)
s=(F(-1,8),F(1,8))
need(add(mul(q(4),sq(s)),s)==q(2),"root")
for i in range(10001):
    c=q(F(i,10000))
    lhs=sub(P(s),P(c))
    rhs=mul(sq(sub(c,s)),add(add(mul(q(4),sq(c)),mul(add(q(4),mul(q(8),s)),c)),add(q(3),mul(q(5),s))))
    need(lhs==rhs and pos(lhs),i)
need(P(q(F(3,5)))==q(F(44,25)**2),"rational test")
need((F(44,25)-1)**2>F(1,2),"strict gap")
cs=(sqrt(33)-1)/8
amp=sqrt(1-cs*cs)*(1+2*cs)
t=acos(cs)
need(abs(sin(t)+sin(2*t)-amp)<1e-12,"numeric attained lock")
print(f"PASS 10001 exact quadratic-field factor checks; exact strict gap control; numerical unrestricted amplitude {amp:.12f}, cohesive {1+sqrt(2)/2:.12f}")
