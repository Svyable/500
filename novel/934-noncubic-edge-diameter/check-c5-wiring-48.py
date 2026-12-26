"""C5 four-star final scalar and actual port-graph controls.
Written graph transport is in C5-48-WRITTEN.md; this is not Lean.
"""
from itertools import combinations, product
from collections import Counter
def need(p,why):
    if not p: raise ValueError(why)
def scalar(sizes):
    types=single=bad=0
    for m in product(range(1,4),repeat=5):
        if tuple(m.count(k) for k in (1,2,3))!=sizes: continue
        types+=1
        for c in product(range(5),repeat=4):
            if any(c[s]!=l and c[s^m[l]]!=l for l in range(5)
                   if sizes[m[l]-1]==1 for s in range(4) if s<(s^m[l])): continue
            single+=1
            if all((c[s^m[(c[s]+j)%5]]-c[s])%5 in (2,3)
                   for s in range(4) for j in (1,4)): bad+=1
    return types,single,bad
rows=[scalar((2,1,2)),scalar((3,1,1))]
need(rows==[(30,2430,0),(20,40,0)],("scalar",rows))
print("scalar matching assignments / singleton survivors / bad-rule survivors",rows)
SPECS=[
 [(0,2,1),(1,3,1),(0,1,2),(1,2,2),(2,3,2),(0,3,2)],
 [(0,2,1),(0,3,1),(1,2,1),(1,3,1),(0,1,3),(2,3,3)]
]
def shapes(spec):
    cap=[[1,2,2] for _ in range(4)]
    seen=set(); out=[]; raw=0
    def canonical(E):
        def port(s,p,mask): return 3-p if p and (mask>>s)&1 else p
        return min(tuple(sorted((a,port(a,p,m),b,port(b,q,m))
                                for a,p,b,q in E)) for m in range(16))
    def rec(k,E):
        nonlocal raw
        if k==len(spec):
            raw+=1; key=canonical(E)
            if key not in seen: seen.add(key); out.append(E)
            return
        a,b,n=spec[k]
        for C in combinations(product(range(3),repeat=2),n):
            if n==1 and all(p and q for p,q in C): continue
            ca=Counter(p for p,q in C); cb=Counter(q for p,q in C)
            if any(ca[p]>cap[a][p] or cb[p]>cap[b][p] for p in range(3)): continue
            for p in range(3): cap[a][p]-=ca[p]; cap[b][p]-=cb[p]
            rec(k+1,E+tuple((a,p,b,q) for p,q in C))
            for p in range(3): cap[a][p]+=ca[p]; cap[b][p]+=cb[p]
    rec(0,()); return raw,out
COVERS=[a for a in product(range(5),repeat=3) if len(set(a))==3 and
       (lambda t:(t[0]-t[1])%5 in (2,3))(sorted(set(range(5))-set(a)))]
def colors(E):
    incident=[[[] for _ in range(3)] for _ in range(4)]
    for k,(a,p,b,q) in enumerate(E): incident[a][p].append(k); incident[b][q].append(k)
    triples=[incident[s][0]+incident[s][p] for s in range(4) for p in (1,2)]
    touching=[[t for t,tr in enumerate(triples) if i in tr] for i in range(10)]
    label=[0]+[-1]*9; count=[1]+[0]*4
    def possible(t):
        tr=triples[t]
        for c in COVERS:
            if any(label[i]>=0 and label[i]!=v for i,v in zip(tr,c)): continue
            add=Counter(v for i,v in zip(tr,c) if label[i]<0)
            if any(count[v]+n>2 for v,n in add.items()): continue
            yield c
    def rec(left):
        if left==0:
            yield tuple(label); return
        best=None; domain=None
        for i in range(10):
            if label[i]>=0: continue
            ds={v for v in range(5) if count[v]<2}
            for t in touching[i]: ds&={c[triples[t].index(i)] for c in possible(t)}
            if not ds: return
            if domain is None or len(ds)<len(domain): best,domain=i,ds
            if len(ds)==1: break
        for v in sorted(domain):
            label[best]=v; count[v]+=1
            yield from rec(left-1)
            count[v]-=1; label[best]=-1
    yield from rec(9)
def actual(E,c):
    adj=[[] for _ in range(32)]; edges=[]
    def edge(a,b): adj[a].append(b); adj[b].append(a); edges.append((a,b))
    for i in range(5): edge(i,(i+1)%5); edge(i,5+i)
    for k,(a,p,b,q) in enumerate(E):
        edge(5+c[k],10+k); edge(10+k,20+3*a+p); edge(10+k,20+3*b+q)
    for a in range(4): edge(20+3*a,21+3*a); edge(20+3*a,22+3*a)
    need(all(len(xs)==3 for xs in adj) and len(edges)==48,"degree")
    for a in range(32):
        reached=set()
        for b in adj[a]:
            for v in adj[b]:
                if v==a: continue
                if v in adj[a] or v in reached: return None
                reached.add(v)
    ds=[]
    for a in range(32):
        d=[99]*32; d[a]=0; q=[a]
        for u in q:
            if d[u]==3: continue
            for v in adj[u]:
                if d[v]==99: d[v]=d[u]+1; q.append(v)
        ds.append(d)
    return sum(min(ds[a][c],ds[a][d],ds[b][c],ds[b][d])>=4
               for (a,b),(c,d) in combinations(edges,2))
rows=[]; minimum=999
for spec in SPECS:
    raw,Elist=shapes(spec); n=g=proper=0
    for E in Elist:
        for c in colors(E):
            n+=1; f=actual(E,c)
            if f is None: continue
            g+=1; minimum=min(minimum,f)
            need(f>0,("no-far witness",E,c))
            if all(len({c[k] for k,(a,p,b,q) in enumerate(E) if s in (a,b)})==5 for s in range(4)): proper+=1
    rows.append((raw,len(Elist),n,g,proper))
need(rows==[(5112,360,1248,1248,328),(32,2,4,4,0)] and minimum==30,(rows,minimum))
print("raw / quotient / labeled / girth>=5 / all labels per star",rows,"min far pairs",minimum)
