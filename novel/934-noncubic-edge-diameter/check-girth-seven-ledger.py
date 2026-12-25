#!/usr/bin/env python3
"""Exact finite controls for the actual-girth-seven contact identities.

These are negative/positive controls on actual cubic graphs, not a
finite enumeration of the target 51-edge class.
"""
from itertools import combinations, permutations
from collections import deque, Counter

def require(ok, msg):
    if not ok:
        raise ValueError(msg)

def add(g,a,b):
    require(a!=b, "loop")
    g[a].add(b); g[b].add(a)

def mcgee():
    g=[set() for _ in range(24)]
    for i in range(24):
        add(g,i,(i+1)%24)
        add(g,i,(i+(12,7,-7)[i%3])%24)
    return g

def tutte_coxeter():
    pts=list(combinations(range(6),2))
    lines=[]
    for p in pts:
        rem=set(range(6))-set(p)
        for q in combinations(sorted(rem),2):
            r=tuple(sorted(rem-set(q)))
            line=tuple(sorted((p,q,r)))
            if line not in lines:
                lines.append(line)
    require(len(lines)==15, "wrong line count")
    g=[set() for _ in range(30)]
    for j,line in enumerate(lines):
        for p in line:
            add(g,pts.index(p),15+j)
    return g

def distances(g):
    out=[]
    for a in range(len(g)):
        d=[None]*len(g);d[a]=0;q=deque([a])
        while q:
            v=q.popleft()
            for w in g[v]:
                if d[w] is None:
                    d[w]=d[v]+1;q.append(w)
        require(all(v is not None for v in d),"disconnected")
        out.append(d)
    return out

def simple_paths(g,a,length):
    def dfs(path):
        if len(path)==length+1:
            yield tuple(path);return
        for v in sorted(g[path[-1]]):
            if v not in path:
                yield from dfs(path+[v])
    return dfs([a])

def verify(g,expect):
    n=len(g);require(all(len(a)==3 for a in g),"not cubic")
    d=distances(g)
    require(not any(p[-1] in g[p[0]] for a in range(n) for k in range(2,6)
                    for p in simple_paths(g,a,k)),"girth below seven")
    roots=[(u,v) for u in range(n) for v in sorted(g[u])]
    doubles=set();same=set();opp=set();extra_single=set();extra_double=set()
    W=I=0
    for u,v in roots:
        layer3={x for x in range(n) if min(d[u][x],d[v][x])==3}
        sides={x:tuple(b for b,w in enumerate((v,u)) if d[w][x]==3) for x in layer3}
        for x in layer3:
            if len(sides[x])==2:
                doubles.add(((u,v),x))
            for y in g[x]&layer3:
                I+=1
                W+=len(sides[x])*len(sides[y])
                if len(sides[x])==2:
                    (extra_double if len(sides[y])==2 else extra_single).add(((u,v),(x,y)))
                for b in sides[x]:
                    for c in sides[y]:
                        (same if b==c else opp).add(((u,v),(x,y,b,c)))
    actual_same={((x,y),((v,u)[b],b)) for ((u,v),(x,y,b,c)) in same}
    predicted_same={((x,y),(z,b)) for ((x,y),z) in doubles for b in range(2)}
    require(len(actual_same)==len(same) and actual_same==predicted_same,"same-side bijection")
    C8=[]
    for a in range(n):
        for p in simple_paths(g,a,7):
            if p[-1] in g[a]:
                C8.append(p)
    predicted_opp={((w[0],w[1]),(w[5],w[4],1,0)) for w in C8}
    predicted_opp|={((w[0],w[1]),(w[4],w[5],0,1)) for w in C8}
    require(len(predicted_opp)==2*len(C8) and predicted_opp==opp,"opposite-side C8 bijection")
    require(len(C8)%8==0,"C8 free rotation")
    thetas=[]
    for a in range(n):
        P3=list(simple_paths(g,a,3));P4=list(simple_paths(g,a,4))
        by_end={}
        for p in P4:by_end.setdefault(p[-1],[]).append(p)
        for p in P3:
            for q,r in permutations(by_end.get(p[-1],[]),2):
                pp,qq,rr=set(p[1:-1]),set(q[1:-1]),set(r[1:-1])
                if pp.isdisjoint(qq) and pp.isdisjoint(rr) and qq.isdisjoint(rr):
                    thetas.append((p,q,r))
    predicted_extra=Counter()
    for p,q,r in thetas:
        predicted_extra[((p[0],q[1]),(p[-1],r[-2]))]+=1
        predicted_extra[((q[1],p[0]),(p[-1],r[-2]))]+=1
    # Without the no-double-double cut each double-double event has
    # TWO choices for the side of its second endpoint. This is exactly
    # why the actual target needs no_double_double_inner.
    require(set(predicted_extra)==(extra_single|extra_double),"theta event support")
    require(all(predicted_extra[e]==1 for e in extra_single),"singleton theta uniqueness")
    require(all(predicted_extra[e]==2 for e in extra_double),"double-double theta multiplicity")
    require(len(thetas)%4==0,"theta free reversal/exchange")
    B,S,O,J,DD=len(doubles),len(same),len(opp),len(extra_single),len(extra_double)
    require(S==2*B and O==2*len(C8) and J+2*DD==2*len(thetas),"weighted bijection cardinal")
    require(W-I==2*J+3*DD,"weighted expansion")
    require((W-I==2*J)==(DD==0),"negative control absent")
    got=(B,S,O,J,DD,len(C8),len(thetas),W-I)
    require(got==expect,("control mismatch",got,expect))
    print("n",n,"B S O J DD C8words thetaWords W-I",got)

if __name__=="__main__":
    verify(mcgee(),(448,896,1088,192,224,544,320,1056))
    verify(tutte_coxeter(),(0,0,2880,0,0,1440,0,0))
