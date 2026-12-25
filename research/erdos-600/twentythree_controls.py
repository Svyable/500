"""Exact, reduced 23-vertex incidence obstruction; no graph enumeration.
Written model transport is in TWENTYTHREE.md; this is not a Lean proof."""
from collections import defaultdict
from itertools import combinations_with_replacement
from functools import lru_cache

def require(condition, detail):
    if not condition:
        raise ArithmeticError(detail)

def nbits(x):
    return x.bit_count()

def pair_type(k):
    return divmod(k, 10)

def scenario(D, tp, special):
    R=6 if D==0 else 7
    T=10-R
    lo=4 if D==0 else 5
    pair=lo+6
    out10=D==2 and special<0
    Y=24 if special<0 else 25
    flag=lambda i: 0 if i<R else (2 if out10 and i==9 else 1)
    missX=[]; start=0
    for size in tp:
        for i in range(size):
            missX.append((1<<(start+i))|(1<<(start+(i+1)%size)))
        start+=size
    N=[0]*12
    for i in range(6):
        for j in range(6):
            if not ((missX[i]>>j)&1):
                N[i]|=1<<(6+j);N[6+j]|=1<<i
    opts=defaultdict(list)
    for x in range(64):
        for y in range(64):
            z=y if special<0 else y&~(1<<special)
            if all(not (x>>i&1) or (z&a)==z for i,a in enumerate(missX)):
                opts[10*nbits(x)+nbits(y)].append(x|(y<<6))
    ks=sorted(opts)
    def edge(a,b,hh):
        cm=4095^(a|b)
        return nbits(cm)<=4 and not (hh and cm&63) and not any(
            (cm>>x&1) and (nbits(z&~a)>=4 or nbits(z&~b)>=4)
            for x,z in enumerate(N))
    @lru_cache(None)
    def tyedge(i,j,hh):
        return any(edge(a,b,hh) for a in opts[i] for b in opts[j])
    def high_type(k):
        x,y=pair_type(k)
        return x+y<=9 and y<=T and (x+y==0 or any(tyedge(k,j,False) for j in ks)) and (
            x<=6-lo or any(tyedge(k,j,True) for j in ks))
    def low_type(k,f):
        x,y=pair_type(k)
        return f<=x+y<=9+f and (x+y==f or any(tyedge(k,j,False) for j in ks))
    ht=[k for k in ks if high_type(k)]
    lt=[k for k in ks if low_type(k,1)]
    lt10=[k for k in ks if low_type(k,2)]
    def multiset(ks,n):
        for a in combinations_with_replacement(ks,n):
            x=sum(k//10 for k in a);y=sum(k%10 for k in a)
            if x<=18 and y<=Y:
                yield a,x,y
    groups=defaultdict(list)
    for l,x,y in multiset(lt,T-1 if out10 else T):
        for lower in lt10 if out10 else [0]:
            groups[(x+lower//10,y+lower%10)].append(l+(lower,) if out10 else l)
    stats=[0,0,0,0,0,0] # types, profiles, partial nodes, full, degree-pass, high-pass
    near=[]
    for h,hx,hy in multiset(ht,R):
        if not (6*(R-5)<=hx<=18):
            continue
        for l in groups.get((18-hx,Y-hy),[]):
            stats[0]+=1
            a=h+l
            deg=[k//10+k%10-flag(i) for i,k in enumerate(a)]
            if any(deg[i]>sum(i!=j and tyedge(k,w,i<R and j<R)
                              for j,w in enumerate(a)) for i,k in enumerate(a)):
                continue
            if any(max(0,k//10-(6-lo))>sum(i!=j and tyedge(k,w,True)
                              for j,w in enumerate(h)) for i,k in enumerate(h)):
                continue
            stats[1]+=1
            order=sorted(range(10),key=lambda i:len(opts[a[i]]))
            caps=[3]*6+[5 if j==special else 4 for j in range(6)]
            rm=[0]*6;over=[0]*6;mask=[-1]*10
            rem=[[0]*12 for _ in range(11)]
            for k in range(9,-1,-1):
                i=order[k]
                for j in range(12):
                    rem[k][j]=rem[k+1][j]+int(pair_type(a[i])[j>=6]>0)
            def test():
                allowed=[0]*10
                for i in range(10):
                    for j in range(i+1,10):
                        if edge(mask[i],mask[j],i<R and j<R):
                            allowed[i]|=1<<j;allowed[j]|=1<<i
                if any(deg[i]>nbits(allowed[i]) for i in range(10)):
                    return
                stats[4]+=1
                req=[]
                for i in range(R):
                    x=a[i]//10
                    req.append(max(0,x-(6-lo),*(
                        0 if mask[i]>>j&1 else pair-(R+1-rm[j])-(6-x)
                        for j in range(6))))
                if any(req[i]>nbits(allowed[i]&((1<<R)-1)) for i in range(R)):
                    near.append((tuple(mask),tuple(req)))
                    return
                stats[5]+=1
                raise ArithmeticError(("survived",D,tp,special,a,mask,req))
            def go(k):
                stats[2]+=1
                if k==10:
                    if any(caps) or any(not(R-5<=x<=R+1-lo) for x in rm):
                        return
                    stats[3]+=1
                    test()
                    return
                i=order[k]
                last=max((mask[j] for j in order[:k] if flag(j)==flag(i) and a[j]==a[i]),default=-1)
                for z in opts[a[i]]:
                    if z<last or any(c<(z>>j&1) or c-(z>>j&1)>rem[k+1][j] or
                         (i<R and j<6 and rm[j]+(z>>j&1)>R+1-lo)
                         for j,c in enumerate(caps)):
                        continue
                    overlap=(z&63&N[6+special]) if special>=0 and (z>>(6+special)&1) else 0
                    if any(b+(overlap>>j&1)>1 for j,b in enumerate(over)):
                        continue
                    mask[i]=z
                    for j in range(12):
                        caps[j]-=z>>j&1
                        if j<6:
                            if i<R:rm[j]+=z>>j&1
                            over[j]+=overlap>>j&1
                    go(k+1)
                    for j in range(12):
                        caps[j]+=z>>j&1
                        if j<6:
                            if i<R:rm[j]-=z>>j&1
                            over[j]-=overlap>>j&1
                    mask[i]=-1
            go(0)
    return stats,near

if __name__=="__main__":
    expected=[
      (0,(6,),-1,[32,0,0,0,0,0]),
      (0,(4,2),-1,[2369,13,55,0,0,0]),
      (0,(3,3),-1,[32,0,0,0,0,0]),
      (0,(2,2,2),-1,[2369,23,5288,982,6,0]),
      (2,(6,),-1,[5,0,0,0,0,0]),
      (2,(6,),0,[5760,37,990,4,1,0]),
      (2,(4,2),-1,[176,6,24,0,0,0]),
      (2,(4,2),0,[58133,223,7346,20,0,0]),
      (2,(4,2),4,[5760,37,1972,10,1,0]),
      (2,(3,3),-1,[5,0,0,0,0,0]),
      (2,(3,3),0,[5760,37,896,4,1,0]),
      (2,(2,2,2),-1,[176,13,1905,372,0,0]),
      (2,(2,2,2),0,[58133,213,104374,2739,0,0])]
    actual=[]
    for D,tp,special,reference in expected:
        got,near=scenario(D,tp,special)
        require(got==reference,(D,tp,special,got,reference))
        require(len(near)==got[4],("missing negative control",D,tp,special))
        actual.append(got)
        print(D,tp,special,got)
    require(sum(row[3] for row in actual)==4131,"complete row assignments")
    require(sum(row[4] for row in actual)==9,"dropped high-degree premise controls")
    print("Reduced incidence obstruction verified; 4131 complete rows, 9 total-degree controls, 0 full survivors.")
