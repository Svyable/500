from fractions import Fraction as F
from itertools import product

# Exact finite checks of the abstract operator theorem in dimension one.
count=0
for k0,k1,k2,d,h,x0,x1,x2 in product(map(F,[-2,-1,0,1,2]),repeat=8):
    y=x0+h*x1+h*h*x2
    f=x0+k0*x0
    residual=y+(k0+h*k1+h*h*k2+d)*y-f
    rhs=h*(x1+k0*x1+k1*x0)+h*h*(x2+k0*x2+k1*x1+k2*x0)+h**3*(k1*x2+k2*x1)+h**4*k2*x2+d*y
    if residual!=rhs: raise ValueError("response polynomial factorization")
    count+=1
# Root correction signs, including vanishing first/second coefficients a=0.
roots=0
for a,c,d,u,up,v,w in product(map(F,[-1,0,1]),repeat=7):
    if not d: continue
    C=u/d
    K2=(C*up-v)/d
    K3=-w/d
    r1=-a*C
    r2=a*a*K2+a*c*K3
    if d*r1+a*u or d*r2+a*r1*up+a*a*v+a*c*w: raise ValueError("root coefficient sign")
    if a==0 and (r1 or r2): raise ValueError("p=1")
    roots+=1
print(f"PASS: {count} exact residual identities and {roots} root coefficients")

# Noncontractive nilpotent control: K(a,b)=(2b,0), norm_inf K=2,
# K^2=0, (I-K)(I+K)=I. This is outside the small-contraction premise.
for a,b in product(map(F,[-2,-1,0,1,2]),repeat=2):
    r=(a+2*b,b)
    recovered=(r[0]-2*r[1],r[1])
    if recovered!=(a,b): raise ValueError("noncontractive Neumann control")
print("PASS: 25 noncontractive nilpotent Neumann controls")

# Actual constant-kernel iterate against exact factorial majorant.
from math import factorial
kernel_checks=0
for q,L,n in product(map(F,[0,1,2,3,4]),map(F,[0,1,2,3,4]),range(12)):
    actual=q**n*L**(2*n)/factorial(2*n)
    majorant=(q*L**2/2)**n/factorial(n)
    if actual>majorant or (n==1 and actual!=majorant): raise ValueError("factorial kernel control")
    kernel_checks+=1
print(f"PASS: {kernel_checks} constant-kernel factorial checks")
