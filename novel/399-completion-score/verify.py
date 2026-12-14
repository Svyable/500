"""Integer-only verifier for the two trifference lower bounds. Python 3.10+."""
from math import lcm, gcd
from functools import lru_cache
from collections import Counter
from pathlib import Path
ROOT=Path(__file__).resolve().parent
N=43589145600
B=10**9
S=10**28
def require(ok,why):
    if not ok: raise ValueError(why)
def atanh2(a,b):
    # Enclose S*log((b+a)/(b-a)) for 0<=3a<=b.
    require(0<=3*a<=b and b>0,'range reduction')
    x=S*a//b
    y=x*x//S
    term=x
    acc=0
    for i in range(32):
        acc+=term//(2*i+1)
        term=term*y//S
    return 2*acc
L2=atanh2(1,3)
@lru_cache(maxsize=8192)
def ln(a,b=1):
    require(min(a,b)>0,'nonpositive log')
    p=a.bit_length()-b.bit_length()
    if p>=0:b<<=p
    else:a<<=-p
    if a<b:a*=2;p-=1
    # 2*atanh(x) enclosure width 1024/S suffices, see the proof note.
    return p*L2+atanh2(a-b,a+b)+max(p,0)*1024+1024
def load_counts(base):
    triple=Counter()
    with (ROOT/('bk.dat' if base else 'bkt.dat')).open() as f:
        if base:require(f.readline().split()==['14',str(N)],'bad table header')
        for line in f:
            row=list(map(int,line.split()))
            if base:row.insert(4,0)
            a,b,c,d,k,v=row
            require(min(a,b,c,d)>=0 and a+b+c+d==14 and v>0 and abs(k)<=200,'invalid local count')
            triple[a,b,c,d,k]+=v
    pair=Counter({(a,c,k):cnt for (a,b,c,d,k),cnt in triple.items() if b==d==0})
    require(sum(pair.values())==N and sum(triple.values())==113871752600704,'table totals')
    return {2:pair,4:triple}
def audit(base=False,path=None,override=None):
    tables=load_counts(base)
    if base:
        u,r=2709071697,10**9
        delta,den=14873214614,10**9
        g=1162583217
    else:
        u,r=6527,2408
        delta,den=305948674,10**7
        g=1162585135
    if override:g=override
    # Objective multiplied by D0 and by S, with D0 exact for all prefactors.
    D0=lcm(14*r,den)
    U=u*(D0//r)
    target=delta*(D0//den)
    count=[0]*5
    @lru_cache(maxsize=24)
    def supply(n,t):
        # Upper bound each t^(-k) once for the whole table.
        agg=Counter()
        for key,cnt in tables[n].items():
            k=key[-1]
            a,b=(B,t) if k>=0 else (t,B)
            top,bot=a**abs(k),b**abs(k)
            agg[key[1:-1]]+=cnt*((top*S+bot-1)//bot)
        return list(agg.items())
    def local(n,t,w):
        weights=supply(n,t)
        # Clear B^14 from the homogeneous polynomial. w_0=1 throughout.
        pw=[[x**i for i in range(15)] for x in w]
        if n==2:
            a,b=pw
            z=sum(cnt*b[i]*a[14-i] for (i,),cnt in weights)
        else:
            a,b,c,d=pw
            z=sum(cnt*b[i]*c[j]*d[k]*a[14-i-j-k] for (i,j,k),cnt in weights)
        return ln(z,S*(N if n==2 else N*N)*B**14)
    def variable(n,t,v,d):
        # Sum v_s^d c_s^(1-d) t^(weight * mismatch), exact.
        q=9 if n==2 else 81
        e=37+d if base else 76+2*d
        num=sum(x**d*(8 if i==0 else 1)**(d-1)*(t if i>=n//2 else B)**e for i,x in enumerate(v))
        return ln(num*q**(d-1),8**(d-1)*B**(d+e))
    if path is None:path=ROOT/('direct.cert' if base else 'new.cert')
    with open(path) as f:
        it=iter(f)
        def walk(n,vs,depth):
            require(depth<100,'depth')
            row=next(it).split()
            if row[0]=='S':
                i,j=map(int,row[1:])
                require(0<=j<i<n,'edge')
                # Each vertex is a vector of integer numerators, denominator = sum.
                a,b=vs[i],vs[j]
                x,y=sum(a),sum(b)
                z=tuple(i*y+j*x for i,j in zip(a,b))
                g0=gcd(*z)
                mid=tuple(i//g0 for i in z)
                left,right=vs.copy(),vs.copy()
                left[i]=mid;right[j]=mid
                return max(walk(n,left,depth+1),walk(n,right,depth+1))
            require(row[0]=='W' and len(row)==2*n,'bad witness')
            t,*args=map(int,row[1:])
            require(all(x>0 for x in args) and (0<t<=B if n==2 else t>=B),'tilt sign or evaluation point')
            w=[B]+args[:n-1]
            v=[B]+args[n-1:]
            value=(U//14)*local(n,t,w)+target*ln(B,t)+(4 if n==2 else 8)*D0*ln(g,10**9)
            for d,num in [(2,3*r-u),(3,u-2*r)]:
                value+=(num*(D0//r))*variable(n,t,v,d)
            mx=-10**100
            for z in vs:
                tot=sum(z)
                ent=sum(x*ln(x*B*B,tot*w[i]*v[i]) for i,x in enumerate(z) if x)
                hi=value-((-U*ent)//tot)
                require(hi*10**9 < -S*D0,('failed vertex',n,count[n],z,hi))
                mx=max(mx,hi)
            count[n]+=1
            return mx
        for n in [2,4]:
            vs=[(1,)+(0,)*(n-1)]+[(0,)+(1,)*k+(0,)*(n-1-k) for k in range(1,n)]
            worst=walk(n,vs,0)
            print(g,n,count[n],'cells',n*count[n],'vertices; upper margin <=',worst,'/',S*D0,flush=True)
        require(next(it,None) is None,'trailing tree records')
if __name__=='__main__':
    audit(True)
    audit(False)
