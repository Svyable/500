# Exact integer controls, independent of Lean proof and optimizer formula.
# Weighted LIS/LDS via Fenwick prefix-max in O(k² log k).
def require(ok, label):
    if not ok:
        raise ValueError(label)
def cap(a):
    vals = sorted(set(a))
    idx = {v:i+1 for i,v in enumerate(vals)}
    n = len(vals)
    def go(rev):
        fw=[0]*(n+1)
        ans=0
        for v in a:
            p=idx[v] if not rev else n+1-idx[v]
            i=p; m=0
            while i:
                m=max(m,fw[i]); i-=i&-i
            m+=v; ans=max(ans,m)
            while p<=n:
                fw[p]=max(fw[p],m); p+=p&-p
        return ans
    return max(go(False),go(True))
for k in [131,132,133,134,257,258]:
    j=k-1;t=(k-3)//2;q=t+2;d=j-2*t
    f=(t*t*(j-t)-2*q*q)//(d*q)
    D=q*f;E=t*f-2
    a=[D+r-c for r in range(t) for c in range(j-t)]
    a += [E+r-c for r in range(q) for c in range(q)]
    a += [D+r-c for r in range(t,j) for c in range(j)]
    a += [0]*(k*k-len(a))
    N=sum(a); S=j*D+j*(j-1)//2
    require(len(a)==k*k and min(a)>=0, "word size/nonnegative")
    require(cap(a)<=S, "actual weak chain cap")
    require(N>=k*j*D, "mass threshold")
    require(N+k*k*(k-1)//2>k*S,"beats affine formula")
    require(d*q*f+2*q*q<=t*t*(j-t),"budget")
    require(d*q*(f+1)+2*q*q>t*t*(j-t),"F+1 mutant")
    B=N//(k*k)+1
    require(1000*B> 35*k**3, "finite control gain")
    print(k,d,f,N,S,B)
