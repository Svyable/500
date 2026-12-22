#!/usr/bin/env python3
"""Independent certification checker (audit of Green route; cf. nil-commits/
Arithmetica4 claim ((699/200)^(1/3)+eps)N^(1/3), not verified here).
Checker for Green B3 test function p(x)=5/2-40(x-1/2)^4, gamma(p)>1/7.
Modes: exact Fraction certificate (finite terms + tail bound as in Lean),
mpmath high precision, falsifier/boundary controls. Run: python3 -O check_gamma.py
"""
from fractions import Fraction as F
import sys
if not __debug__:
    pass  # explicit checks below, not bare asserts
def require(cond, msg):
    if not cond:
        print("FAIL:", msg); sys.exit(1)

# pi bounds used in Lean (Mathlib Real.pi_gt_d6 : 3.141592 < pi, pi_lt_d6 : pi < 3.141593)
PI_LO, PI_HI = F(3141592,10**6), F(3141593,10**6)

# Coefficient bounds from pi bounds (checked below):
# 40/pi^2<=405285/100000, 960/pi^4>=985533/100000,
# 240/pi^3<=774040/100000, 1920/pi^5>=627410/100000
require(F(40)/PI_LO**2 <= F(405285,100000), "coeff even1")
require(F(960)/PI_HI**4 >= F(985533,100000), "coeff even2")
require(F(240)/PI_LO**3 <= F(774040,100000), "coeff odd1")
require(F(1920)/PI_HI**5 >= F(627410,100000), "coeff odd2")
def a_upper(r):
    if r % 2 == 0:
        return F(405285,100000*r*r) - F(985533,100000*r**4)
    return F(774040,100000*r**3) - F(627410,100000*r**5)

R = 60
# q_r = ceil(a_upper(r)^(4/3) * 10^6)/10^6, certified by q^3 >= a_upper^4
qs = []
for r in range(1, R+1):
    A = a_upper(r)
    require(A > 0, f"a_upper({r})>0")
    # binary search integer n with (n/10^6)^3 >= A^4
    lo, hi = 0, 3_000_000
    while lo < hi:
        mid = (lo+hi)//2
        if F(mid,10**6)**3 >= A**4: hi = mid
        else: lo = mid+1
    q = F(lo,10**6)
    require(q**3 >= A**4, f"term cert r={r}")
    # tightness: (q-1e-6)^3 < A^4 unless q=0 (boundary control)
    require(q == 0 or (q-F(1,10**6))**3 < A**4, f"term tight r={r}")
    qs.append(q)
finite = sum(qs, F(0))
print(f"finite sum r=1..{R} upper = {float(finite):.10f}")

# Tail bound as in Lean: pairs k>=30 (r=2k+1,2k+2):
# even term <= (13/2)/(2k+2)^(8/3) [(4053/1000)^4<=(13/2)^3],
# odd term <= (31/2)/(2k+1)^4 [(7741/1000)^4<=(31/2)^3],
# pair <= (105/100) k^(-8/3) [2^(8/3)>=63/10 since 2^8>=(63/10)^3;
#   30^(4/3)>=93 since 93^3<=30^4; (13/2)/(63/10)+(31/32)/93<=105/100],
# sum_{k>=30} k^(-8/3) <= int_{29}^inf x^(-8/3) = (3/5)29^(-5/3) <= (3/5)/273
require(F(4053,1000)**4 <= F(13,2)**3, "tail even coeff")
require(F(7741,1000)**4 <= F(31,2)**3, "tail odd coeff")
require(2**8 >= F(63,10)**3, "2^(8/3)>=6.3")
require(93**3 <= 30**4, "30^(4/3)>=93")
require(F(13,2)/F(63,10) + F(31,32)/93 <= F(105,100), "pair coeff")
require(273**3 <= 29**5, "29^(5/3)>=273")
tail = F(105,100)*F(3,5)/273
print(f"tail upper = {float(tail):.10f}")
S_upper = finite + tail
print(f"S <= {float(S_upper):.10f}; 14^(1/3)={14**(1/3):.10f}")
require(S_upper**3 < 14, "S^3<14  <=> gamma>1/7")
print(f"S_upper^3 = {float(S_upper**3):.8f} < 14  margin {float(14-S_upper**3):.6f}")
print(f"gamma >= 2/S_upper^3 = {float(2/S_upper**3):.10f} > 1/7={1/7:.10f}")

# Falsifier controls: wrong p (quadratic, as in task brief) integral != 2;
# dropping tail / using R=12 must NOT certify; gamma for p==2 const would differ.
require(F(5,2)-F(40,12) != 2, "quadratic p integral !=2 (falsifier)")
require(F(5,2)-F(40,80) == 2, "quartic p integral ==2")
fin12 = sum(qs[:12], F(0)); tail12 = F(105,100)*F(3,5)/9  # pairs k>=6, int_5: 5^(5/3)>=9
require(9**3 <= 5**5, "5^(5/3)>=9")
require((fin12+tail12)**3 >= 14, "R=12 certificate must fail (boundary/falsifier)")
# sign/positivity boundary: even formula positive iff pi^2 r^2>24 (r=2 ok), odd iff pi^2 r^2>8 (r=1 ok)
require(PI_LO**2*4 > 24 and PI_LO**2 > 8, "positivity boundaries")

# mpmath high precision cross-check (optional: exact Fraction certificate
# above is the proof; mpmath only cross-checks Green S1/S2 numerics)
try:
    from mpmath import mp, mpf, pi as mpi
except ImportError:
    print("mpmath unavailable: exact certificate PASS, numeric cross-check skipped")
    print("ALL CHECKS PASS")
    raise SystemExit(0)
mp.dps = 40
def pt(r):
    if r % 2 == 0: return abs(40/(mpi**2*r**2)-960/(mpi**4*r**4))
    return abs(240/(mpi**3*r**3)-1920/(mpi**5*r**5))
S = sum(pt(r)**(mpf(4)/3) for r in range(1, 20001))
# tail beyond 20000 < 6.6*0.6/20000^(5/3) ~ 3e-7, negligible at printed precision
gamma = 2*S**-3
print(f"mpmath S(<=20000)={mp.nstr(S,15)} gamma={mp.nstr(gamma,15)} 1/gamma={mp.nstr(1/gamma,15)}")
require(gamma > mpf(1)/7, "mpmath gamma>1/7")
S1 = sum((1/mpf(r)**2-24/(mpi**2*r**4))**(mpf(4)/3) for r in range(2,20001,2))
S2 = sum((1/mpf(r)**3-8/(mpi**2*r**5))**(mpf(4)/3) for r in range(1,20001,2))
print(f"S1={mp.nstr(S1,10)} S2={mp.nstr(S2,10)} (Green: 0.0839757, 0.1219299)")
require(abs(S1-mpf('0.0839757')) < mpf('1e-6') and abs(S2-mpf('0.1219299')) < mpf('1e-6'), "S1 S2 match Green")
print("ALL CHECKS PASS")
