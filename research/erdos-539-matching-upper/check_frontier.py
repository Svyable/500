from fractions import Fraction as Q
from itertools import product
def check(p):
    if not p:
        raise RuntimeError("exact control failed")
for W in range(2,9):
    F=[(a,b) for a in range(W*W+1) for b in range(W*W+1) if W*W<=a+b<=W*W+W-1]
    D={(max(x-a,0),max(y-b,0)) for (x,y),(a,b) in product(F,repeat=2)}
    expected={(a,0) for a in range(W*W+1)}|{(0,b) for b in range(1,W*W+1)}|{(j+1,k-j) for j in range(W-1) for k in range(j+1,W-1)}
    check(D==expected)
    check(2*len(D)==2*(2*W*W+1)+(W-1)*(W-2))
    if W>=3:
        check(len(D)>2*W*W+1)
p=Q(999,1000)
A=Q(163,40)
c=Q(5,2)
for s in range(8):
    t=2**s
    if t>=16: 
        check(c<=p*A**t)
        check(8**t<=(p-p*p)*A**(2*t))
    c=c*c+8**t
for s in range(10,21):
    t=2**s
    for j in range(101):
        u=Q(593,250)*t*(1+Q(j,100))
        L=u*u
        e=Q(4391,3125)*t+2*t*(L+Q(t,50000))/(4*t-1)-L/2
        check(e<=Q(1779,2000)*u)
t=1024
u=Q(593,125)*t
L=u*u
e=Q(4391,3125)*t+2*t*(L+Q(t,50000))/(4*t-1)-L/2
check(e>Q(887,1000)*u)
print("Exact set equality, triangle count, recurrence tail, scalar grid, and 0.887 mutant control passed.")
