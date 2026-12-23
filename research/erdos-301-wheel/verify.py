"""Independent exact RUP replay; every initial CNF clause reconstructed."""
from fractions import Fraction as F
from pathlib import Path
import json,sys,itertools,math
folder=Path(sys.argv[1] if len(sys.argv)>1 else 'ladder4,3,2,2')
data=json.loads((folder/'data.json').read_text())
D,T=data['D'],data['T']
def require(p):
    if not p: raise ValueError("certificate condition failed")
require(D==sorted(math.prod(p**i for p,i in zip(data['P'],z)) for z in itertools.product(*(range(e) for e in data['K']))))
def mask(L):
    return sum(1<<(2*abs(l)+(l<0)) for l in set(L))
def code(L):return str(mask(L))
def replay(rec):
    t,n,r=rec['t'],rec['n'],rec['r']
    require(t==T[r-1] and n==sum(d<=t for d in D))
    es=rec['edges']
    for e in es:
        require(len(set(e))==len(e) and all(0<=i<n for i in e))
        require(F(1,D[min(e)])==sum(F(1,D[i]) for i in e if i!=min(e)))
    def v(i,j): return n+i*r+j
    clauses=[[i+1 for i in e] for e in es]
    for i in range(n):
        clauses += [[-i-1,v(i+1,1)]]
        clauses += [[-v(i,j),v(i+1,j)] for j in range(1,r+1)]
        clauses += [[-i-1,-v(i,j-1),v(i+1,j)] for j in range(2,r+1)]
    clauses += [[-v(n,r)]]
    prev=[(sum(d<=u for d in D),j) for j,u in enumerate(T[:r-1],1)]
    clauses += [[v(i,j)] for i,j in prev]
    if prev: clauses += [[-i-1] for i in range(prev[-1][0],n)]
    require(clauses==rec['clauses'])
    rows={}
    for s in Path(rec['file']).read_text().splitlines():
        a=s.split()
        if not a or a[1]=='d':continue
        a=list(map(int,a)); z=a.index(0)
        require(a[-1]==0 and all(i>0 for i in a[z+1:-1]))
        rows[a[0]]=(a[1:z],a[z+1:-1])
    last=next(i for i in reversed(rows) if not rows[i][0])
    needed=set(); stack=[last]
    while stack:
        i=stack.pop()
        if i in needed or i not in rows:continue
        needed.add(i);stack+=rows[i][1]
    db={i+1:mask(c) for i,c in enumerate(clauses)}
    idx={i:i-1 for i in db}; steps=[]
    for i,(c,h) in rows.items():
        if i not in needed:continue
        f=mask(c); success=False
        for j in h:
            if j not in db: raise ValueError(('unknown',i,j))
            live=db[j]&~f
            if live==0:
                success=True;break
            if live&(live-1):raise ValueError(('not unit',r,i,j))
            l=live.bit_length()-1; f|=1<<(l^1)
        if not success:raise ValueError(('no conflict',r,i))
        idx[i]=len(clauses)+len(steps); steps.append((mask(c),[idx[j] for j in h]))
        db[i]=mask(c)
    require(db[last]==0)
    print('VERIFIED',r,t,n,'clauses',len(clauses),'steps',len(steps))
    return clauses,steps
for rec in data["cert"]:
    replay(rec)
