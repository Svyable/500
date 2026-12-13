"""Exact cyclic heavy-support lifting audit, conditional on the 40-word moment/pair-table hypotheses.
Full cyclic multisets (including short orbits and multiplicity 2) and restricted distinct full orbits.
The final test is pair-table compatibility, NOT full trifference for surviving families.
"""
from itertools import combinations
from collections import defaultdict

def guard(ok,msg):
    if not ok: raise SystemExit(msg)

def orbit(a): return tuple(sorted({((a<<i)|(a>>(10-i)))&1023 for i in range(10)}))
def allorbs(k): return sorted({orbit(sum(1<<i for i in s)) for s in combinations(range(10),k)})
def families(k):
    O=allorbs(k)
    def rec(i,remaining,F):
        if remaining==0: yield F;return
        for j in range(i,len(O)):
            o=O[j]
            for mult in (1,2):
                if mult*len(o)<=remaining: yield from rec(j+1,remaining-mult*len(o),F+o*mult)
    return list(rec(0,20,()))
def moment(F): return tuple(sum((m&(1|(1<<d)))==(1|(1<<d)) for m in F) for d in range(1,6))
def graph(F):
    G=[set() for _ in range(10)]
    for i,j,k in combinations(range(40),3):
        a,b,c=F[i],F[j],F[k];s=(a&~(b|c))|(b&~(a|c))|(c&~(a|b))
        if not s:return None
        if s&(s-1)==0:
            p,q=(u for u in (i,j,k) if not F[u]&s);G[s.bit_length()-1].add((p,q))
    return G
def opts(F,G,i):
    light=[u for u in range(40) if not F[u]>>i&1];adj=defaultdict(list)
    for u,v in G[i]:adj[u].append(v);adj[v].append(u)
    colors={};comps=[]
    for u in light:
        if u in colors:continue
        q=[u];colors[u]=0
        for v in q:
            for w in adj[v]:
                if w not in colors:colors[w]=1-colors[v];q.append(w)
                elif colors[w]==colors[v]:return None
        comps.append(tuple(sum(1<<v for v in q if colors[v]==b) for b in (0,1)))
    H=[sum(1<<u for u in range(40) if F[u]>>j&1) for j in range(10) if j!=i]
    out=[]
    # Fix one component orientation: swapping the two light labels throughout a
    # column preserves all the constraints. Branch and bound ten exact marginals.
    def vec(m): return (m.bit_count(),)+tuple((m&h).bit_count() for h in H)
    anchor,*rest=comps
    rest.sort(key=lambda ab:sum(abs(a-b) for a,b in zip(vec(ab[0]),vec(ab[1]))),reverse=True)
    V=[tuple((m,vec(m)) for m in ab) for ab in rest]
    low=[(0,)*10 for _ in range(len(V)+1)];high=low.copy()
    for k in range(len(V)-1,-1,-1):
        a,b=V[k][0][1],V[k][1][1]
        low[k]=tuple(x+min(y,z) for x,y,z in zip(low[k+1],a,b))
        high[k]=tuple(x+max(y,z) for x,y,z in zip(high[k+1],a,b))
    def rec(k,r,m):
        if any(x<lo or x>hi for x,lo,hi in zip(r,low[k],high[k])):return
        if k==len(V):out.append(m);return
        for a,v in V[k]:rec(k+1,tuple(x-y for x,y in zip(r,v)),m|a)
    rec(0,tuple(x-y for x,y in zip((13,)+(5,)*9,vec(anchor[0]))),anchor[0])
    return out
def solve(choices):
    if not choices:return True
    i=min(choices,key=lambda j:len(choices[j]));rest={j:v for j,v in choices.items() if j!=i}
    for a in choices[i]:
        nxt={j:[b for b in vs if (a&b).bit_count()==4] for j,vs in rest.items()}
        if all(nxt.values()) and solve(nxt):return True
    return False

def main():
    A=defaultdict(list)
    for F in families(3):A[moment(F)].append(F)
    stages=[0]*5;restricted=[0]*5;first=None;survivors=[]
    for B in families(4):
        for F3 in A.get(tuple(4-x for x in moment(B)),[]):
            F=F3+B
            r=len(set(F))==40 and all(len(orbit(m))==10 for m in F)
            def step(i):
                stages[i]+=1
                if r:restricted[i]+=1
            step(0);G=graph(F)
            if G is None:continue
            step(1)
            if first is None:first=F
            O=opts(F,G,0)
            if O is None:continue
            step(2)
            if not O:continue
            step(3)
            choices={i:opts(F,G,i) for i in range(10)}
            if all(choices.values()) and solve(choices):step(4);survivors.append(F)
    print('orbits',len(allorbs(3)),len(allorbs(4)),'families',len(families(3)),len(families(4)))
    print('restricted',restricted,'full cyclic multiset',stages)
    print('survivors',survivors)
    print('witness',first)
    guard(restricted==[165,60,36,8,0],'restricted mismatch')
    guard(stages==[191,64,40,12,4],'full cyclic mismatch')
    guard(all(len(set(F))==20 and all(F.count(m)==2 for m in set(F)) for F in survivors),'survivor multiplicity mismatch')
    # Explicit relaxation witness, independent of enumeration ordering.
    W=tuple(x for a in (35,73,23,43) for x in orbit(a))
    guard(len(W)==len(set(W))==40,'witness distinct')
    guard(sum(m.bit_count()==3 for m in W)==20 and sum(m.bit_count()==4 for m in W)==20,'witness weights')
    guard(all(sum(bool(m&(1<<i)) for m in W)==14 for i in range(10)),'witness first moments')
    guard(all(sum(m&((1<<i)|(1<<j))==((1<<i)|(1<<j)) for m in W)==4 for i,j in combinations(range(10),2)),'witness second moments')
    guard(graph(W) is not None,'witness triple coverage')
    guard(graph((W[0],)*3+W[3:]) is None,'negative control: triple duplicate')
if __name__=='__main__':main()
