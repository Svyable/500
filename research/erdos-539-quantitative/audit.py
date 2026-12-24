"""Independent exact rational controls for the exponent recurrence."""
from fractions import Fraction as Q

def require(c, name):
    if not c:
        raise RuntimeError(name)

def ceil(x):
    return -(-x.numerator // x.denominator)

def delta(d):
    return Q(1, 2*11**max(d-1,0))

def test(u,v):
    a,b=Q(1,2)+u,Q(1,2)+v
    k=ceil(2/(u+v))
    R=k*a+b
    T=1+(2*k-1)*a+(1+Q(1,k))*b
    require(k>=2 and 2<=(u+v)*k<=3,'parameter')
    require(T>=1 and 0<=R<=T,'positive denominator')
    require(2*R-T == u+v-b/k,'asymmetric identity')
    require(R/T-Q(1,2)>=2*u*v/11,'product excess')
    return R/T-Q(1,2)
n=0
for den in range(2,81):
    for i in range(1,den//2+1):
        for j in range(1,den//2+1):
            test(Q(i,den),Q(j,den))
            n+=1
dcount=0
for d in range(2,101):
    for l in range(1,d):
        r=d-l
        require(delta(d)==2*delta(l)*delta(r)/11,'dimension split')
        require(test(delta(l),delta(r))>=delta(d),'growth induction')
        require(2*l*l+2*r*r+d+2<=2*d*d,'constant budget')
        dcount+=1
require(test(Q(1,2),Q(1,2))==Q(1,22),'sharp scalar equality')
require(test(Q(1,2),Q(1,2))<Q(1,2)*Q(1,2)/5,'false stronger control')
print(f'{n} exact parameter pairs, {dcount} dimension splits, stronger-false control rejected')
