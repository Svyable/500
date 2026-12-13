"""Exact independent checker of the first-four-head LP dual. No LP solver."""
import itertools,json,math,sys,collections,copy
N,R,H,T=25,8,4,591261
P=list(itertools.combinations(range(N-R+H),H));I={p:i for i,p in enumerate(P)}
C=[math.comb(N-1-p[-1],R-H) for p in P]
def require(b,msg):
    if not b:raise ValueError(msg)
def pair_rows():
    tau=tuple(3*i+2 for i in range(R));out=set()
    for c in itertools.combinations(range(N),R):
        if all(x>=y for x,y in zip(c,tau)):continue
        comp=[x for x in range(N) if x not in c];b=tuple(comp[2*i+1] for i in range(R))
        if all(x>=y for x,y in zip(b,tau)):continue
        out.add(tuple(sorted((b[:H],c[:H]))))
    return out
def filler_ok(ps):
    U=set(itertools.chain.from_iterable(ps))
    if len(U)!=3*H:return False
    return all(N-1-t-sum(x>t for x in U)>=(R-H)*(3-k)
               for k,t in enumerate(sorted(p[-1] for p in ps)))
def verify(cert,pairs,target=T):
    D=cert['D'];require(type(D) is int and D>0,'denominator')
    a=[0]*len(P);total=0
    for row in cert['rows']:
        w=row['weight'];kind=row['kind'];ps=[tuple(p) for p in row['pats']]
        require(type(w) is int and w>0 and all(p in I for p in ps),'weight or head')
        if kind=='S':
            require(len(ps)==2 and ps[0]!=ps[1] and all(x<=y for x,y in zip(*ps)),'shift')
            a[I[ps[0]]]-=w;a[I[ps[1]]]+=w
        elif kind=='P':
            require(len(ps)==2 and tuple(sorted(ps)) in pairs,'canonical pair');total+=w
            for p in ps:a[I[p]]+=w
        elif kind=='M':
            require(len(ps)==3 and filler_ok(ps),'matching filler');total+=2*w
            for p in ps:a[I[p]]+=w
        else:raise ValueError('unknown row')
    bound=total+sum(max(0,D*c-u) for c,u in zip(C,a))
    require(bound<=D*target,f'dual bound {bound}/{D} > {target}')
    return bound,D,collections.Counter(r['kind'] for r in cert['rows'])
if __name__=='__main__':
    cert=json.load(open(sys.argv[1]));pairs=pair_rows()
    require(len(P)==5985 and len(pairs)==7139 and sum(C)==1081575,'counts')
    require(sum(c for c,p in zip(C,P) if p[0]<=1)==T,'star')
    print('exact PASS',verify(cert,pairs))
    for name,mut in [('target-1',lambda c:c),('negative-weight',lambda c:c['rows'][0].update(weight=-1)),
                     ('bad-matching',lambda c:next(r for r in c['rows'] if r['kind']=='M').update(pats=[[0,1,2,3]]*3)),
                     ('reverse-shift',lambda c:next(r for r in c['rows'] if r['kind']=='S')['pats'].reverse())]:
        c=copy.deepcopy(cert);mut(c)
        try:verify(c,pairs,T-1 if name=='target-1' else T)
        except ValueError:print('rejected',name)
        else:raise ValueError('falsifier accepted '+name)
