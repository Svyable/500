from fractions import Fraction as Q
from itertools import product
def check(p):
    if not p:
        raise RuntimeError("variable width control failed")
def parts(F):
    D={tuple(a-b for a,b in zip(x,y)) for x,y in product(F,repeat=2)}
    return len(D),len({tuple(max(a,0) for a in d) for d in D})
for V in range(2,7):
    F=[(a,b) for a in range(V*V+1) for b in range(V*V+1) if V*V<=a+b<=V*V+2*V-1]
    d,q=parts(F)
    check(q<=4*V*V and d<=8*V**3)
    check(len(F)>=2*V*(V*V+1-2*V))
    if V==2:
        K=V
        M=V*V+1
        G={(j,*(a+j*M for a in x),*(b-j*M for b in y)) for j,x,y in product(range(K),F,F)}
        dg,qg=parts(G)
        check(len(G)==K*len(F)**2 and qg<=q*q+2*(K-1)*d and dg==(2*K-1)*d*d)
        check(qg>q*q)
# Normalized coefficients with step K=t²V.
for s in range(7):
    t=2**s
    C=Q(8**t,2)
    D=Q(64**t,8*t*t)
    B=Q(8**t,4*t*t)
    check(C*C==2*t*t*D)
    check(C*C+2*t*t*D==Q(8**(2*t),2))
    check(2*t*t*D*D==Q(64**(2*t),8*(2*t)**2))
    check(t*t*B*B==Q(8**(2*t),4*(2*t)**2))
for s in range(20,31):
    t=2**s
    for j in range(101):
        u=Q(154,75)*t*(1+Q(j,100))
        L=u*u
        e=Q(104001,50000)*t+2*t*(L-Q(103,50)*t)/(4*t-1)-L/2
        check(e<=Q(77,100)*u)
t=2**20
u=Q(308,75)*t
L=u*u
e=Q(104001,50000)*t+2*t*(L-Q(103,50)*t)/(4*t-1)-L/2
check(e>Q(76,100)*u)
print("Wide base, separated finite gadget, exact balancing identities, scalar and 0.76 mutant passed.")
