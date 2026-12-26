#!/usr/bin/env python3
"""Independent finite check of the three residual m=7,t=0,r=1 C9 profiles.

Only necessary local conditions are tested: exact outer degree, reciprocal
adjacency, short-cycle exclusions, and coverage of each C9 edge by each
outer edge. No general NoFar test, no imported DFS, no solver. The search
uses neighborhood masks, binary compatibility, arc consistency and MRV.
It is an independent numerical/written checkpoint, not a Lean certificate.
It uses explicit exceptions, not assertions, so -O does not disable checks.
"""
from itertools import combinations

PROFILES = [
    ([33,2,132,8,16,64,256], [[4,6],[0],[1],[1],[2],[3],[3],[4],[5],[5],[6]]),
    ([33,2,132,8,16,64,256], [[3,6],[0],[1],[1],[2],[3],[4],[4],[5],[5],[6]]),
    ([33,2,68,8,16,128,256], [[3,6],[0],[1],[1],[2],[3],[4],[4],[5],[5],[6]]),
]
EXPECTED = [(2959,2270,8), (2893,2221,8), (6752,5226,7)]
N = 16
FULL9 = (1 << 9) - 1

def bits(mask):
    while mask:
        b = mask & -mask
        yield b.bit_length() - 1
        mask ^= b

def bit(i):
    return 1 << i

def mask9(indices):
    out = 0
    for i in indices:
        out |= bit(i % 9)
    return out

def slots4(k):
    return mask9([k-2,k-1,k,k+1])

def slots2(k):
    return mask9([k-1,k])

def tight(a,b,c,d):
    return slots4(a) | slots2(b) | slots2(c) | slots2(d) == FULL9

def cyclic(i,j):
    return min((i-j)%9,(j-i)%9)

def arc_controls():
    triples = []
    paired = []
    for b in range(9):
        for c in range(9):
            if (any(tight(0,b,c,x) for x in range(9))
                and any(tight(b,0,c,y) for y in range(9))
                and any(tight(c,0,b,z) for z in range(9))):
                triples.append((b,c))
        for d in range(9):
            for e in range(9):
                if tight(0,b,d,e) and tight(b,0,d,e):
                    paired.append((b,d,e))
    if triples != [(3,6),(6,3)]:
        raise ValueError(triples)
    if paired != [(3,5,7),(3,7,5),(6,2,4),(6,4,2)]:
        raise ValueError(paired)
    if any(cyclic(d,e)!=2 for _,d,e in paired):
        raise ValueError("paired separation")
    for P,Y in PROFILES:
        raw=[sum(P[r] for r in ys) for ys in Y]
        singles={next(bits(m)) for m in raw if m.bit_count()==1}
        for a in singles:
            for b in singles:
                for c in singles:
                    if (any(tight(a,b,c,x) for x in singles)
                        and any(tight(b,a,c,y) for y in singles)
                        and any(tight(c,a,b,z) for z in singles)):
                        raise ValueError(("all-single tight triple",a,b,c))
        for m in raw:
            if m.bit_count()==2 and cyclic(*bits(m))!=4:
                raise ValueError("high pair separation")
    print("arc controls", triples, paired)

def check_profile(P,Y):
    Y = Y + [[] for _ in range(5)]
    raw = [sum(P[r] for r in ys) for ys in Y]
    deg = [3-len(ys) for ys in Y]
    s4 = [0]*N
    s2 = s4.copy()
    for i,m in enumerate(raw):
        for k in bits(m):
            s4[i] |= slots4(k)
            s2[i] |= slots2(k)

    # Core includes C9 (0..8), the 7 distinct spokes (9..15), and
    # the known spoke-child incidences to outer vertices (16..31).
    # No outer-outer edge is presumed.
    adj = [[] for _ in range(32)]
    def add(a,b):
        adj[a].append(b); adj[b].append(a)
    for i in range(9):
        add(i,(i+1)%9)
    for r,m in enumerate(P):
        for i in bits(m):
            add(9+r,i)
    for u,ys in enumerate(Y):
        for r in ys:
            add(16+u,9+r)
    dist = []
    for u in range(N):
        d = [99]*32
        d[16+u]=0
        queue=[16+u]
        for x in queue:
            for y in adj[x]:
                if d[y]==99:
                    d[y]=d[x]+1
                    queue.append(y)
        dist.append(d[16:])

    forb2 = [sum(bit(i) for i,x in enumerate(d) if x<3) for d in dist]
    slot_or = [0]*(1<<N)
    f2_or = [0]*(1<<N)
    for m in range(1,1<<N):
        b=m&-m
        k=b.bit_length()-1
        slot_or[m]=slot_or[m^b]|s2[k]
        f2_or[m]=f2_or[m^b]|forb2[k]

    # One edge cannot close a core path of length <=4. Two edges
    # from the same outer center cannot close a core path <=3.
    domains=[]
    for u in range(N):
        cand=[]
        for vs in combinations((v for v in range(N) if v!=u and dist[u][v]>=5),deg[u]):
            if any(dist[v][w]<4 for v,w in combinations(vs,2)):
                continue
            cand.append(sum(bit(v) for v in vs))
        domains.append(sorted(cand))

    def compatible(u,nbr,v,other):
        forward=bool(nbr&bit(v))
        if forward != bool(other&bit(u)):
            return False
        inter=nbr&other
        if forward:
            if inter: return False  # triangle
            a=nbr^bit(v); b=other^bit(u)
            # Actual short-walk slot cover; no spoke-spoke links (t=0).
            if (s4[u]|s4[v]|slot_or[a]|slot_or[b]) != FULL9:
                return False
            # Opposite third vertices at core distance <=2 would
            # close a cycle of length <=5 via the central outer edge.
            return (f2_or[a]&b)==0
        if inter and inter&(inter-1):
            return False  # two shared neighbors give a 4-cycle
        if inter and dist[u][v]<4:
            return False  # common neighbor + core path <=3
        return True

    # Supports as integer bitsets; no full graph enumeration and no
    # unbounded cache. Every deleted assignment lacks a necessary
    # reciprocal/cover/short-cycle support in another domain.
    support = [[None]*N for _ in range(N)]
    for u in range(N):
        for v in range(u+1,N):
            a=[0]*len(domains[u]); b=[0]*len(domains[v])
            for i,M in enumerate(domains[u]):
                for j,L in enumerate(domains[v]):
                    if compatible(u,M,v,L):
                        a[i] |= bit(j)
                        b[j] |= bit(i)
            support[u][v]=a
            support[v][u]=b
    nodes=prunes=maxdepth=0
    def propagate(D):
        changed=True
        while changed:
            changed=False
            for u in range(N):
                new=0
                for i in bits(D[u]):
                    if all(u==v or support[u][v][i]&D[v] for v in range(N)):
                        new|=bit(i)
                if not new: return False
                if new!=D[u]:
                    changed=True
                    D[u]=new
        return True

    def dfs(D,depth):
        nonlocal nodes,prunes,maxdepth
        nodes+=1
        maxdepth=max(maxdepth,depth)
        if not propagate(D):
            prunes+=1
            return False
        candidates=[u for u in range(N) if D[u].bit_count()>1]
        if not candidates:
            return True
        u=min(candidates,key=lambda u:(D[u].bit_count(),u))
        opts=list(bits(D[u]))
        # The unique q=2 vertex has one outside neighbor. At root
        # only, equal Y labels are interchangeable coordinate names.
        # Permuting identical child labels fixes core, slots and degree.
        if depth==0 and u==0:
            seen=set()
            keep=[]
            for i in opts:
                v=next(bits(domains[u][i]))
                sig=tuple(Y[v])
                if sig not in seen:
                    seen.add(sig); keep.append(i)
            opts=keep
        for i in opts:
            E=D.copy()
            E[u]=bit(i)
            if dfs(E,depth+1):
                return True
        return False
    found=dfs([(1<<len(d))-1 for d in domains],0)
    if found:
        raise ValueError("local admissible neighborhood assignment found")
    return nodes,prunes,maxdepth

if __name__=="__main__":
    arc_controls()
    for i,(P,Y) in enumerate(PROFILES):
        got=check_profile(P,Y)
        if got!=EXPECTED[i]:
            raise ValueError((i,got,EXPECTED[i]))
        print("profile",i+1,"UNSAT, nodes/prunes/maxdepth",got)
