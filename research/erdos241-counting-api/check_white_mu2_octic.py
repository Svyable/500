"""Erdos 241 White mu2^2 octic upper bound checker. Exact Fractions, two routes.
Candidate f(x)=56797/80640-(19/2)x^2+316x^4-2776x^6+7681x^8 on [-1/2,1/2].
Controls survive python3 -O (explicit raises, no bare assert)."""
from fractions import Fraction as F
from math import comb
def check(cond,msg):
    if not cond: raise SystemExit("FAIL: "+msg)
C=[F(56797,80640),F(-19,2),F(316),F(-2776),F(7681)]  # coeff of x^(2i)
MASS=[2*F(1,2)**(2*i+1)/(2*i+1) for i in range(5)]
check(sum(C[i]*MASS[i] for i in range(5))==1,"mass != 1")
# positivity SOS: p(u)=7681*u^2*(u-1388/7681)^2 + R2*(u-delta)^2 + eps, u=x^2
a=F(1388,7681); R2=C[2]-C[4]*a*a; R1=C[1]; R0=C[0]
delta=-R1/(2*R2); eps=R0-R1*R1/(4*R2)
check(R2>0 and eps>0,"SOS remainder not positive")
# identity check coefficientwise in u
lhs=[C[0],C[1],C[2],C[3],C[4]]
rhs=[R2*delta*delta+eps, -2*R2*delta, C[4]*a*a+R2, -2*C[4]*a, C[4]]
check(lhs==rhs,"SOS identity mismatch")
print(f"positivity: f >= eps = {eps} = {float(eps):.10f} (SOS, R2={float(R2):.6f}, delta={float(delta):.8f})")
check(sum(C[i]*F(1,4)**i for i in range(5))<5,"boundary f(1/2) >= 5")
print(f"boundary f(1/2)={float(sum(C[i]*F(1,4)**i for i in range(5))):.10f} < 5; f(0)={float(C[0]):.10f}")
# Route A: pair matrix M_(ij),(kl)=2 int_0^1 G_ij G_kl, G_ij=autoconv of monomials
def gpoly(i,j):
    res=[F(0)]*(2*i+2*j+2)
    for k in range(2*j+1):
        coef=F(comb(2*j,k))*((-1)**k); p=2*i+k+1
        res[2*j-k]+=coef*F(1,2)**p/p
        for s in range(p+1): res[2*j-k+s]-=coef*F(comb(p,s))*F(-1,2)**(p-s)/p
    return res
def inner(p,q): return sum(x*y/F(i+j+1) for i,x in enumerate(p) for j,y in enumerate(q))
G=[[gpoly(i,j) for j in range(5)] for i in range(5)]
def energy(c): return sum(c[i]*c[j]*c[k]*c[l]*2*inner(G[i][j],G[k][l])
                           for i in range(5) for j in range(5) for k in range(5) for l in range(5))
EA=energy(C)
# Route B: g(t)=sum c_i c_j G_ij on [0,1], E=2 int g^2 ; also g(1)=0 boundary
g=[F(0)]*18
for i in range(5):
    for j in range(5):
        for t,coef in enumerate(G[i][j]): g[t]+=C[i]*C[j]*coef
EB=2*inner(g,g)
check(EA==EB,"routes disagree")
check(sum(g)==0,"g(1) != 0")
print("gPoly coeffs:",[str(x) for x in g])
E=F(106861964042014278654886933,184636539772268663439360000)
check(EA==E,"energy != claimed exact rational")
sextic=F(231417857351469731,398239733219328000)
check(F(1,2)<F(4,7)<F(574636066,10**9)<F(574642912,10**9)<E<sextic<F(3821180009,6518191680)<F(3,5),"direction chain")
print(f"E = {E} = {float(E):.12f}")
print(f"improvement over sextic {float(sextic-E):.12f}; gap to White upper {float(E)-0.574642912:.12f}")
# falsifiers
check(E>F(5787,10000),"falsifier E<=0.5787 unexpectedly true")
check(E>F(574642912,10**9),"falsifier E<=White upper unexpectedly true")
for dc8 in (10,-10):
    c=list(C); c[4]+=dc8; c[0]=1-sum(c[i]*MASS[i] for i in range(1,5))
    check(energy(c)>E,f"perturbation c8{dc8:+d} did not worsen")
    print(f"falsifier control c8{dc8:+d}: E={float(energy(c)):.12f} > E")
# independent numeric route: Gauss-Legendre convolution + energy
import numpy as np
xg,wg=np.polynomial.legendre.leggauss(120)
def fv(x): return sum(float(C[i])*x**(2*i) for i in range(5))
def autoconv_num(t):
    lo,hi=max(-0.5,t-0.5),min(0.5,t+0.5)
    if hi<=lo: return 0.0
    y=0.5*(hi-lo)*xg+0.5*(hi+lo)
    return 0.5*(hi-lo)*float(np.sum(wg*fv(y)*fv(t-y)))
tt=wg.copy()  # nodes on [-1,1] (kink at 0: split)
Enum=0.0
for a,b in [(-1,0),(0,1)]:
    ts=0.5*(b-a)*xg+0.5*(b+a)
    Enum+=0.5*(b-a)*float(np.sum(wg*np.array([autoconv_num(t) for t in ts])**2))
check(abs(Enum-float(E))<1e-9,f"numeric route {Enum} vs {float(E)}")
print(f"numeric Gauss-Legendre E={Enum:.12f} (agrees <1e-9)")
print("ALL CHECKS PASS")
