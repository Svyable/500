"""Independent finite control for the compressed n=34 C6 tube.
The algebraic argument is the proof; this enumerates the canonical
quotient only, not arbitrary 34-vertex cubic graphs.
"""
from itertools import combinations

def check(ok,msg):
    if not ok: raise ValueError(msg)

def cd(i,j): return min((i-j)%6,(j-i)%6)

def graph(edges):
    n=34; a=[set() for _ in range(n)]
    for u,v in edges:
        check(u!=v and v not in a[u],"simple")
        a[u].add(v);a[v].add(u)
    check(len(edges)==51 and all(len(s)==3 for s in a),"cubic")
    return a

def girth6(a):
    # Every radius-two rooted tree must be induced.
    for r in range(34):
        seen={r}|a[r]; second=set()
        for v in a[r]:
            kids=a[v]-{r}
            if kids&seen or kids&second: return False
            second.update(kids)
        if any(a[v]&second for v in second): return False
    return True

def outside(a,u,v):
    seen={u,v};front={u,v}
    for _ in range(3):
        new=set()
        for x in front:new.update(a[x])
        front=new-seen;seen.update(front)
    return set(range(34))-seen

# Efficient alternative avoids repeated BFS per edge pair.
def no_far(a,edges):
    for u,v in edges:
        o=outside(a,u,v)
        if any(x in o and y in o for x,y in edges): return False
    return True

def enum(pat):
    e=sum(pat); P=pat*2; req=[4-v for v in P]
    types=[(i,j) for i,j in combinations(range(6),2)
           if cd(i,j)==3 or cd(i,j)==2 and P[i] and P[j]]
    types += [(0,2,4),(1,3,5)]
    stats=[0,0,0,0,0] # profiles, assignments, matchings, girth>=6, no far
    def profiles(idx,remain,b,c,z):
        if idx==len(types):
            if b==c==0 and not any(remain):
                stats[0]+=1; wire(z)
            return
        t=types[idx]; limit=min(b if len(t)==2 else c,*(remain[i] for i in t))
        for v in range(limit+1):
            rr=tuple(x-v*(i in t) for i,x in enumerate(remain))
            profiles(idx+1,rr,b-(len(t)==2)*v,c-(len(t)==3)*v,z+(t,)*v)
    def wire(z):
        base=[(i,(i+1)%6) for i in range(6)]
        base += [(i,6+i) for i in range(6)]
        base += [(6+i,12+2*i+j) for i in range(6) for j in range(2)]
        base += [(12+2*i+j,12+2*(i+3)+j) for i in range(3) for j in range(pat[i])]
        choices=[]
        for i in range(6):
            ids=[j for j,t in enumerate(z) if i in t]
            local=[]
            for s in combinations(ids,2-(P[i]>0)):
                # If neither Y is matched, swap their labels to make smallest Z meet Y0.
                if P[i]==0 and s[0]!=ids[0]: continue
                pairs=[(12+2*i+(j not in s),24+j) for j in ids]
                if any(len(z[x-24])==2 and cd(*z[x-24])==2 and y-12-2*i>=P[i]
                       for y,x in pairs): continue
                local.append(pairs)
            choices.append(local)
        def assign(i,edges):
            if i<6:
                for p in choices[i]: assign(i+1,edges+p)
                return
            stats[1]+=1
            q2=[j for j,t in enumerate(z) if len(t)==2]
            def match(todo,extra):
                if not todo:
                    stats[2]+=1; E=edges+extra; a=graph(E)
                    if girth6(a):
                        stats[3]+=1
                        if no_far(a,E): stats[4]+=1
                    return
                u=todo[0]
                for v in todo[1:]:
                    labels=set(z[u])|set(z[v])
                    if any(i not in labels and (i+1)%6 not in labels for i in range(6)): continue
                    match([j for j in todo if j not in (u,v)],extra+[(24+u,24+v)])
            match(q2,[])
        assign(0,base)
    profiles(0,tuple(req),6+2*e,4-2*e,())
    return stats

expected={
    (0,0,0): [1,729,5832,416,0],
    (1,0,0): [1,729,26244,0,0],
    (2,0,0): [1,324,62208,0,0],
    (1,1,0): [4,738,158544,0,0]
}
for p,r in expected.items():
    got=enum(p);check(got==r,(p,got,r));print(p,got)

# Counterexample to assuming that checking the six cycle roots suffices.
edges=[(0,1),(1,2),(2,3),(3,4),(4,5),(5,0),(12,20),(3,31),(14,9),(5,29),(15,31),(15,6),(28,30),(18,26),(19,9),(13,11),(22,13),(13,6),(7,20),(21,25),(24,27),(17,10),(10,33),(25,6),(19,24),(26,8),(14,7),(16,30),(8,24),(23,2),(27,32),(25,28),(32,18),(32,20),(11,23),(29,22),(21,18),(21,0),(22,9),(26,15),(8,10),(19,12),(1,17),(29,16),(14,23),(4,27),(7,16),(33,31),(28,33),(11,30),(12,17)]
a=graph(edges);check(girth6(a),"girth6 regression")
for u,v in edges[:6]:
    o=outside(a,u,v);check(not any(x in o and y in o for x,y in edges),"cycle cover")
# Independent exact global count.
far=0
for i,(u,v) in enumerate(edges):
    o=outside(a,u,v)
    far+=sum(x in o and y in o for x,y in edges[i+1:])
check(far==158,far)
print("weaker six-root cover mutant: 158 globally far pairs")
