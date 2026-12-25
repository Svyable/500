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

# Exact independent controls for the universal alternating bounds.
def Fpartial(x,n): return sum((-1)**k*x**k/factorial(k)**2 for k in range(n+1))
if Fpartial(F(1),3)!=F(2,9) or Fpartial(F(3,2),4)!=F(-23,1024):
    raise ValueError("universal alternating brackets")
for j in range(151):
    x=F(j,100)
    if 1-x/2<F(1,4): raise ValueError("universal derivative bound")
print("PASS: 153 exact universal bracket/derivative controls")
# Integer p Taylor is exact through order 4, including p=1 zero jet.
count=0
for p,h,u in product(range(1,5),map(F,[F(1,20),F(1,10),F(1,2),1]),map(F,[-2,-1,0,1,2,3])):
    base=1+2*h*u/p
    if base<=0: continue
    A=2*F(p-1,p)*u**2
    B=F(4,3)*F((p-1)*(p-2),p**2)*u**3
    R=F(2,3)*F((p-1)*(p-2)*(p-3),p**3)*u**4
    if (base**p-1)/h != 2*u+h*A+h*h*B+h**3*R:
        raise ValueError("integer physical exponent Taylor")
    count+=1
print(f"PASS: {count} integer physical exponent Taylor controls")
