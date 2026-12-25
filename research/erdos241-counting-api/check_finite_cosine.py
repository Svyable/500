"""Independent exact rational and high-precision controls for the finite cosine dual."""
from fractions import Fraction as F
from decimal import Decimal, getcontext
from itertools import combinations_with_replacement
getcontext().prec=75

def need(p, msg):
    if not p:
        raise RuntimeError(msg)

def cert(k):
    return 2-(F(35,11)-F(25,16))*sum(F(1,(4*j+3)**2) for j in range(k))+k*F(55,56*1000**2)

r=cert(60)
need(r<F(1000,573)<F(7,4),"rational gate")
need(cert(15)>F(1000,573),"dropped-frequency mutation")
need(F(1000,1999)<F(573,1000),"uniform non-autocorrelation shadow")
print("exact norm bound:", Decimal(r.numerator)/Decimal(r.denominator))
print("exact margin:", Decimal((F(1000,573)-r).numerator)/Decimal((F(1000,573)-r).denominator))
print("target cube", (Decimal(2000)/573)**(Decimal(1)/3))

# Independent numerical check, not a substitute for exact kernel calculations.
P=Decimal("3.141592653589793238462643383279502884197169399375105820974944592307816406286")
def sc(x):
    x=(x+P)%(2*P)-P
    while x < -P: x+=2*P
    while x > P: x-=2*P
    s=x;c=Decimal(1);u=x;v=Decimal(1);xx=-x*x
    for k in range(1,85):
        u=u*xx/(2*k*(2*k+1));s+=u
        v=v*xx/((2*k-1)*2*k);c+=v
    return s,c

for L in (1000,1001,2003,10000):
    angles=[P*(4*j+3)/(2*L) for j in (0,1,29,59)]
    if L==1000:
        modes=[[sc(a*(i-L))[1] for i in range(2*L)] for a in angles]
        for j,a in enumerate(angles):
            s,c=sc(a/2)
            need(abs(sum(modes[j])+c/s)<Decimal("1e-63"),"mean")
            for k,b in enumerate(angles):
                need(abs(sum(x*y for x,y in zip(modes[j],modes[k]))-(L if j==k else 0))<Decimal("1e-63"),"gram")
    norm=Decimal(2)
    for j in range(60):
        a=P*(4*j+3)/(4*L)
        s,c=sc(a)
        w=Decimal(5)/(4*(4*j+3))
        norm+=w*w-2*w*c/s/L
    need(norm<Decimal(1000)/573,"norm gate")
    print("L",L,"norm/L",norm)

# Independent exact multiset checks (repeated cell positions allowed).
count=0
for L in range(1,9):
    for k in range(1,6):
        for p in combinations_with_replacement(range(L),k):
            diff=[0]*(2*L);summ=[0]*(2*L)
            for a in p:
                for b in p:
                    diff[a-b+L]+=1;summ[a+b]+=1
            need(not diff[0] and sum(diff)==k*k and sum(x*x for x in diff)==sum(x*x for x in summ),"exact pair ledger")
            count+=1
need(count==2994,"population changed")
print("exact multiset ledgers",count)

# Shifted positive cosine modes: exact integer floor ledgers.
n=300
scale=10**12
i1=sum(400*scale//((80*j+61)**2) for j in range(n))
i2=sum(8000*scale//((80*j+61)*(80*k+61)*(80*(j+k)+122)) for j in range(n) for k in range(n))
need(i1==154611095997 and i2==58170045758,"shifted integer ledgers")
PH=F(3141593,1000000);PL=F(3141592,1000000)
co=1-(PH/40)**2/2;si=PL/20-(PH/20)**3/6
K=F(33,25);L=1000000
N=2+(K*K-8*co*K/PH)*F(i1,scale)-2*si*K*K/PH*F(i2,scale)+K*PH*n/(4*L*L)+K*K*PH*n*n/(24*L*L)
need(N<F(10000,5743),"shifted exact norm certificate")
need(2+(K*K-8*co*K/PH)*F(i1,scale)+K*PH*n/(4*L*L)>F(10000,5743),"drop negative Gram charge mutation")
print("shifted integer ledgers",i1,i2)
print("shifted exact norm bound",Decimal(N.numerator)/Decimal(N.denominator))
print("shifted exact energy lower",Decimal(N.denominator)/Decimal(N.numerator))
print("shifted target cube",(Decimal(20000)/5743)**(Decimal(1)/3))
