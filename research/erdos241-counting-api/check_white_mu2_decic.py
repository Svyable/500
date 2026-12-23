"""Erdos 241 White mu2^2 degree-10 (decic) upper bound checker.
Exact Fractions, two routes + numeric. Candidate: even decic from rounded
Legendre coefficients [1,1187/1000,1121/1000,99/100,101/125,11/20]
(even Legendre P_{2k}(2x) basis), monomial coeffs C below.
Controls survive python3 -O (explicit raises, no bare assert)."""
from fractions import Fraction as F
from math import comb
def check(cond,msg):
    if not cond: raise SystemExit("FAIL: "+msg)
# re-derive monomial coeffs from Legendre basis
def legendre(n):
    if n==0: return [F(1)]
    if n==1: return [F(0),F(2)]
    a,b=legendre(n-2),legendre(n-1); r=[F(0)]*(n+1)
    for i,c in enumerate(b): r[i+1]+=F(2*(2*n-1),n)*c
    for i,c in enumerate(a): r[i]-=F(n-1,n)*c
    return r
A=[F(1),F(1187,1000),F(1121,1000),F(99,100),F(101,125),F(11,20)]
C=[F(0)]*6
for k in range(6):
    for p,cp in enumerate(legendre(2*k)):
        if p%2==0: C[p//2]+=A[k]*cp
check(C==[F(15439,25600),F(456219,32000),F(-90517,160),F(8449287,1000),
          F(-4976829,100),F(508079,5)],"monomial coeffs mismatch")
MASS=[2*F(1,2)**(2*i+1)/(2*i+1) for i in range(6)]
check(sum(C[i]*MASS[i] for i in range(6))==1,"mass != 1")
# positivity + bound: degree-10 Bernstein elevation on u=x^2 in [0,1/4]
d=[C[k]/F(4)**k for k in range(6)]
bern=[sum(F(comb(k,j),comb(10,j))*d[j] for j in range(min(k,5)+1))
      for k in range(11)]
check(min(bern)>0,"Bernstein coeff not positive")
check(max(bern)<6,"Bernstein coeff >= 6 (bound f<=6 fails)")
# Bernstein identity coefficientwise in u
lhs=[C[k] for k in range(6)]+[F(0)]*5
rhs=[F(0)]*11
for k in range(11):
    # bern[k]*C(10,k)*(4u)^k*(1-4u)^(10-k)
    for s in range(11-k):
        rhs[k+s]+=bern[k]*comb(10,k)*F(4)**k*comb(10-k,s)*F(-4)**s
check(lhs==rhs,"Bernstein identity mismatch")
print(f"positivity: Bernstein min {float(min(bern)):.6f} > 0, max "
      f"{float(max(bern)):.6f} < 6; f(0)={float(C[0]):.6f}, "
      f"f(1/2)={float(sum(d)):.6f}")
def gmono(p,q):
    res=[F(0)]*(p+q+2)
    for k in range(q+1):
        coef=F(comb(q,k))*((-1)**k); pp=p+k+1
        res[q-k]+=coef*F(1,2)**pp/pp
        for s in range(pp+1):
            res[q-k+s]-=coef*F(comb(pp,s))*F(-1,2)**(pp-s)/pp
    return res
def inner(p,q): return sum(x*y/F(i+j+1) for i,x in enumerate(p) for j,y in enumerate(q))
def energy(c):
    g=[F(0)]*22
    for i in range(6):
        for j in range(6):
            gp=gmono(2*i,2*j)
            for t,coef in enumerate(gp): g[t]+=c[i]*c[j]*coef
    return 2*inner(g,g),g
EA,g=energy(C)
# Route B: pair matrix
EB=sum(C[i]*C[j]*C[k]*C[l]*2*inner(gmono(2*i,2*j),gmono(2*k,2*l))
       for i in range(6) for j in range(6) for k in range(6) for l in range(6))
check(EA==EB,"routes disagree")
check(sum(g)==0,"g(1) != 0 (boundary)")
E=F(59498424346652682120390662899,103026745486901486250000000000)
check(EA==E,"energy != claimed exact rational")
octic=F(106861964042014278654886933,184636539772268663439360000)
check(F(1,2)<F(4,7)<F(574636066,10**9)<F(574642912,10**9)<E<octic
      <F(231417857351469731,398239733219328000)<F(3821180009,6518191680)
      <F(3,5),"direction chain")
print(f"E = {E} = {float(E):.12f}")
print(f"improvement over octic {float(octic-E):.12f}; "
      f"gap to White upper {float(E)-0.574642912:.12f}")
# falsifiers / boundary controls
check(E>F(5775,10000),"falsifier E<=0.5775 unexpectedly true")
check(E<F(5776,10000),"positive control E<0.5776 failed")
check(E>F(574642912,10**9),"falsifier E<=White upper unexpectedly true")
for da in (F(1,100),F(-1,100)):
    a=list(A); a[5]+=da
    c=[F(0)]*6
    for k in range(6):
        for p,cp in enumerate(legendre(2*k)):
            if p%2==0: c[p//2]+=a[k]*cp
    check(energy(c)[0]>E,"perturbation a5 did not worsen")
    print(f"falsifier control a5{float(da):+.2f}: E={float(energy(c)[0]):.12f} > E")
# independent numeric route: Simpson on exact g coefficients (pure python,
# no numpy -- CI runner has none) + direct convolution spot checks
gf=[float(x) for x in g]
def gnum(t): return sum(gf[k]*t**k for k in range(22))
N=20000; h=1.0/N
Enum=2*(h/3)*(gnum(0.0)**2+gnum(1.0)**2
  +sum((4 if k%2 else 2)*gnum(k*h)**2 for k in range(1,N)))
check(abs(Enum-float(E))<1e-9,f"numeric Simpson route {Enum} vs {float(E)}")
print(f"numeric Simpson E={Enum:.12f} (agrees <1e-9)")
def fv(x): return sum(float(C[i])*x**(2*i) for i in range(6))
for t in (0.0,0.3,0.7,0.95):
    lo,hi=max(-0.5,t-0.5),min(0.5,t+0.5); M=4000; hh=(hi-lo)/M
    conv=(hh/3)*(fv(lo)*fv(t-lo)+fv(hi)*fv(t-hi)
      +sum((4 if k%2 else 2)*fv(lo+k*hh)*fv(t-lo-k*hh) for k in range(1,M)))
    check(abs(conv-gnum(t))<1e-7,f"convolution spot check t={t}: {conv} vs {gnum(t)}")
print("convolution spot checks t=0,0.3,0.7,0.95 agree <1e-7")
print("ALL CHECKS PASS")
