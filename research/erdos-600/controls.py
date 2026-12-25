"""Exact labelled graphs, independent triangle-incidence audit and ladder controls."""
from itertools import combinations
from fractions import Fraction as F
from math import ceil

def check(ok, payload):
    if not ok:
        raise ValueError(payload)

def census(n):
    E = list(combinations(range(n), 2))
    bits = {e: 1 << i for i, e in enumerate(E)}
    triangles = [sum(bits[e] for e in combinations(t, 2))
                 for t in combinations(range(n), 3)]
    expected = [0] * n
    for mask in range(1, 1 << len(E)):
        g = [0]*n
        edges = [(u,v) for i,(u,v) in enumerate(E) if mask >> i & 1]
        for u,v in edges:
            g[u] |= 1 << v
            g[v] |= 1 << u
        counts = [(g[u] & g[v]).bit_count() for u,v in edges]
        ts = [t for t in triangles if t & mask == t]
        check(counts == [sum(bool(t & bits[e]) for t in ts) for e in edges], mask)
        if min(counts) == 0:
            continue
        b = max(counts)
        expected[b] = max(expected[b],len(edges))
        u,v = max(edges,key=lambda e: sum(g[i].bit_count() for i in e))
        d = g[u].bit_count()+g[v].bit_count()
        check(n*d >= 4*len(edges),mask)
        if any(all(mask & bits[e] for e in combinations(t,2))
               for t in combinations(range(n),4)):
            continue
        for k in range(3):
            orig = list(range(n)) + [u,v]*k
            adj = [{j for j,y in enumerate(orig) if g[x] >> y & 1} for x in orig]
            check(sum(map(len,adj)) == 2*(len(edges)+k*(d+k)),mask)
            check(all(1 <= len(a & adj[j]) <= b+k for a in adj for j in a),mask)
            if 4*len(edges) <= n*n:
                check((len(edges)+k*(d+k))*n*n >= len(edges)*(n+2*k)**2,mask)
    return [max(expected[:i+1]) for i in range(1,max(2,n-1))]

table = [census(n) for n in range(1,7)]
check(table == [[0],[0],[3],[3,6],[6,8,10],[6,12,12,15]],table)
print("Cumulative edge maxima by page budget",table)
def level(n,c):
    return next(b for b,m in enumerate(table[n-1],1) if m >= c*n*n)
check([level(n,F(1,3)) for n in (3,4,5)] == [1,2,3],"full page cost")
check([level(n,F(1,4)) for n in (3,4,5,6)] == [1,2,2,2],"quarter")
def ladder(n,m,t):
    for j in range(t):
        m += ceil(F(2*m,n+j))
    return m
check(ladder(8,16,1)==20 and ladder(8,16,3)==30,"quarter loss")
check(ladder(9,18,3)==32,"2/9 tie")
for n in range(1,101):
    for m in range(1,n*n//2+1):
        if 9*m <= 2*n*n:
            check(ladder(n,m,3)*n*n >= m*(n+3)**2,(n,m))
check(ladder(3,3,2)==8 and 3*8<25,"triangle clone failure")
for r in range(2,30):
    # Synthetic jump size two as an input to the signed implication.
    for t in range(2,r+3):
        check(t <= r+2 and t-(r+2) <= 0,(r,t))
print("Clone controls passed")

# Above-quarter gain classification: boundary window around the tight
# first gain, including the quarter q=2P and densities just above it.
# Falsifier control: the sharp family misses the gain target by one,
# so the gain inequalities alone cannot extend past the quarter.
gain_cases = gain_equalities = gain_deficits = 0
for P in range(1, 13):
    for q in range(P+1, 2*P+1):
        for n in range(1, 31):
            d0 = ceil(F(P*n, q))
            for d in range(max(0, d0-1), d0+7):
                if P*n > q*d:
                    continue
                for e in range(max(0, d-3), d+5):
                    if P*n*n + 2*q*d > (n+1)*q*e:
                        continue
                    gain_cases += 1
                    target = 2*(P*n+P)
                    total = q*d + q*e
                    check(total > target or e == d+1, (P, q, n, d, e))
                    check(target <= total + max(0, 2*P-q), (P, q, n, d, e))
                    check((total == target) ==
                          (e == d+1 and 2*q*d+q == target), (P, q, n, d, e))
                    if q == 2*P:
                        check((total == target) ==
                              (e == d+1 and q*d == P*n), (P, q, n, d, e))
                    gain_equalities += total == target
                    gain_deficits += total < target
check((gain_cases, gain_equalities, gain_deficits) == (104274, 258, 454),
      (gain_cases, gain_equalities, gain_deficits))
for s in range(1, 51):
    P, q, n, d, e = 2*s, 4*s-1, 4*s-1, 2*s, 2*s+1
    check(P*n == q*d and P*n*n + 2*q*d <= (n+1)*q*e, s)
    check(q*d + q*e + 1 == 2*(P*n+P), s)
# Exact small equality cases above the quarter: cost rises by exactly
# two over two extra vertices at densities 1/3 and 3/8.
check(level(3, F(1, 3)) == 1 and level(5, F(1, 3)) == 3, "third equality")
check(level(4, F(3, 8)) == 2 and level(6, F(3, 8)) == 4, "three-eighths equality")
print("Above-quarter gain controls passed")

from math import isqrt
for n in range(57,10001):
    t,h = divmod(n-3,6)
    s = isqrt(3*t+5)+1
    a,b = t+s,t-s
    weights = [a]*3+[b]*3+[h+1,1,1]
    tri = [(0,1,2),(3,4,5),(0,3,6),(1,4,7),(2,5,8)]
    edges = [e for tr in tri for e in combinations(tr,2)]
    m = sum(weights[i]*weights[j] for i,j in edges)
    check(sum(weights)==n and min(weights)>0 and max(weights)==a,n)
    check(4*m>=n*n and 6*a<=n+6*s and s*s<=n,n)
    if n < 100 or n % 1000 == 0:
        for i,j in edges:
            pages = [k for k in range(9) if tuple(sorted((i,k))) in edges
                     and tuple(sorted((j,k))) in edges]
            check(len(pages)==1 and weights[pages[0]]<=a,n)
print("Quarter witnesses passed through 10000")

# Edges are formed from distinct rows and columns. Use integer products of
# class sizes for every realized edge and independently enumerate all pages.
def weighted(w, edges):
    links = [set() for _ in w]
    for i,j in edges:
        links[i].add(j)
        links[j].add(i)
    m = sum(w[i]*w[j] for i,j in edges)
    pages = {(i,j): sum(w[k] for k in links[i]&links[j])
             for i,j in edges if w[i]*w[j]}
    check(4*m >= sum(w)**2 and min(pages.values()) >= 1, w)
    return pages

rows = [[1,1,1,1,1,1,1,1,1,1,1,1],[0,2,1,1,2,1,1,1,1,1,1,1],[2,1,1,1,1,2,1,1,1,1,1,1],[1,0,0,0,0,1,0,0,0,0,1,0],[1,1,0,0,0,0,1,0,0,0,0,1],[1,1,0,0,1,0,1,0,0,0,0,1],[1,1,1,0,1,1,0,0,0,0,0,1],[1,1,1,0,1,1,0,0,0,0,1,1],[1,1,1,1,1,1,0,0,0,0,1,1],[1,1,1,0,1,1,0,1,1,0,1,1],[1,1,1,1,1,1,1,0,1,1,0,1],[2,0,1,1,0,1,1,1,1,1,1,1]]
grid_edges = [(i,j) for i,j in combinations(range(12),2)
              if i//4 != j//4 and i%4 != j%4]
for n in range(3,10001):
    k,r = divmod(n-3,12)
    r = (r+3)%12
    w = [c+k for c in rows[r]]
    check(sum(w)==n,n)
    pages = weighted(w,grid_edges)
    check(n <= 6*max(pages.values()) <= n+11,n)
    if r in (0,1,2,3,7,8,9,10):
        check(6*max(pages.values()) <= n+5,n)
    if r == 6:
        check(max(pages.values()) == n//6+1,n)
    if r == 0:
        check(set(pages.values())=={n//6},n)
        for t in combinations(range(12),3):
            if not all(e in pages for e in combinations(t,2)):
                continue
            patterns = {}
            for i in range(12):
                key = tuple(tuple(sorted((i,j))) in pages for j in t)
                check(1<=sum(key)<=2,(n,t,i))
                patterns[key] = patterns.get(key,0)+w[i]
            check(len(patterns)==6 and set(patterns.values())=={n//6},(n,t))
for x in range(4,101):
    u=x*x
    a,b=4*u-1+4*x,4*u-1-4*x
    w=[a]*3+[b]*3+[4,1,1]
    pages=weighted(w,edges)
    check(sum(w)==24*u and max(pages.values())==a,(x,w))
    check(a>=u and b>=2*u and pages[1,4]==1,(x,w))
print("Grid rounding, equality patterns and edit obstruction controls passed")

# Independent normalized extension template. All edges have exactly two core
# pages, and zero or one extra page. Labels 12..15 have unit weight.
supports = [{0,1,2,4,5,6},{0,1,2,8,9,10},{0,3,4,7,8,11},{5,6,7,9,10,11}]
extra_edges = {(0,2),(0,3),(1,3),(2,3)}
core_edges = {(i,j) for i,j in combinations(range(12),2) if i//4 != j//4 and i%4 != j%4}
res_edges = core_edges | {(i,12+j) for j,s in enumerate(supports) for i in s} | {(12+i,12+j) for i,j in extra_edges}
links = [set() for _ in range(16)]
for i,j in res_edges:
    links[i].add(j); links[j].add(i)
profiles = {}
for i,j in res_edges:
    common = links[i]&links[j]
    pair = (sum(x<12 for x in common),sum(x>=12 for x in common))
    profiles[pair] = profiles.get(pair,0)+1
check(profiles == {(2,1):43,(2,0):21},profiles)
for k in range(1,1001):
    w = [k]*12+[1]*4
    m = sum(w[i]*w[j] for i,j in res_edges)
    pages = [sum(w[x] for x in links[i]&links[j]) for i,j in res_edges]
    check(4*m == (12*k+4)**2 and min(pages)>=1 and max(pages)==2*k+1,(k,m))
check(table[3][0] == 3,"n=4 cap-one maximum")
# At k=0 the extra graph has a pendant edge, so coverage fails.
check(not (links[13]&links[15]&set(range(12,16))),"k=0 coverage failure")
print("Residue-four controls passed (1000 exact orders; n=4 and k=0 boundaries)")

# Retained integer degree and page slack: precise odd-order envelope.
for h in range(100):
    for d in range(200):
        defect=max(d-h,0)*max(d-h-1,0)+max(h-d,0)*max(h+1-d,0)
        check(d*d+h*(h+1)==(2*h+1)*d+defect,(d,h))
        check(defect%2==0 and (defect==0)==(d in (h,h+1)),(d,h,defect))
for b in range(1,100):
    n=6*b-1;h=3*b-1
    # arcs must be even; lower threshold is 2*ceil(n^2/4).
    lower=2*((n*n+3)//4);upper=2*((6*n*h*(h+1))//(2*(3*n-1)))
    check((upper<lower)==(b<=2),(b,lower,upper))
    if b in (3,4):check(upper==lower,(b,lower,upper))
print("Odd degree-defect controls passed (20,000 integer pairs, cutoff b=2)")

# The dropped local triangle slack is exactly the ordered induced-four-set count.
for n in range(3,6):
    ed = list(combinations(range(n),2));triangles=list(combinations(range(n),3))
    for mask in range(1<<len(ed)):
        links=[set() for _ in range(n)]
        es=[e for i,e in enumerate(ed) if mask>>i&1]
        for i,j in es:links[i].add(j);links[j].add(i)
        ts=[t for t in triangles if all(j in links[i] for i,j in combinations(t,2))]
        four=sum(6*sum(all((w in links[a])==(w in links[t[0]]) for a in t) for w in range(n)) for t in ts)
        k4=k3iso=0
        for q in combinations(range(n),4):
            qe=[(i,j) for i,j in combinations(q,2) if j in links[i]]
            k4+=len(qe)==6
            k3iso+=len(qe)==3 and sorted(sum(x in e for e in qe) for x in q)==[0,2,2,2]
        check(four==24*k4+6*k3iso,(n,mask,four,k4,k3iso))
        ps=[len(links[i]&links[j]) for i,j in es];b=max(ps,default=0)
        A=2*len(es);Q=sum(len(v)**2 for v in links);T=2*sum(ps);P=2*sum((b-p)*p for p in ps)
        check(n*T+2*four+3*P+6*b*Q<=6*b*T+3*b*n*A,(n,mask))
print("Induced-four-set slack checked on all labelled n=3,4,5 graphs")

# Every triangle has a monochrome edge in each binary partition, with page
# loss paying at least its own missing-page count on triangle-covered edges.
for n in range(3,6):
    ed=list(combinations(range(n),2))
    for mask in range(1<<len(ed)):
        es=[e for i,e in enumerate(ed) if mask>>i&1]
        links=[set() for _ in range(n)]
        for i,j in es: links[i].add(j); links[j].add(i)
        ps=[len(links[i]&links[j]) for i,j in es]; b=max(ps,default=0)
        A=2*len(es);T=2*sum(ps);P=2*sum((b-p)*p for p in ps)
        if all(ps):check(b*A<=T+P,(n,mask))
        for side in range(1<<n):
            same=2*sum(p for (i,j),p in zip(es,ps) if ((side>>i)&1)==((side>>j)&1))
            check(T<=3*same,(n,mask,side))
profiles17=[]
from itertools import product
for a,b,e,f in product(range(4),repeat=4):
    D=6*a+2*b+2*e+6*f
    d=10+2*a+b-2*e-3*f;c=17-a-b-d-e-f
    if D<=6 and c>=0 and d>=0:
        check(6*a+7*b+8*c+9*d+10*e+11*f==146,(a,b,c,d,e,f))
        profiles17.append((a,b,e,f))
check(len(profiles17)==12,profiles17)
# Crown independent-dominating signature, separate finite control of all subsets.
N=[{5+j for j in range(5) if j!=i} for i in range(5)] + [{j for j in range(5) if j!=i} for i in range(5)]
mis=[]
for mask in range(1<<10):
    M={i for i in range(10) if mask>>i&1}
    if all(not (N[i]&M) for i in M) and all(N[i]&M for i in range(10) if i not in M):mis.append(M)
check(len(mis)==7 and sorted(map(len,mis))==[2]*5+[5]*2,mis)
print("Binary triangle tariffs, 12 degree profiles, and crown signatures checked")

for a,b,hole in [(6,6,None),(6,6,(0,6)),(7,5,None)]:
    N=[set() for _ in range(a+b)]
    for i in range(a):
        for j in range(a,a+b):
            if (i,j)!=hole:N[i].add(j);N[j].add(i)
    for mask in range(1<<(a+b)):
        M={i for i in range(a+b) if mask>>i&1}
        if all(len(N[i]&M)<=3 for i in M):check(len(M)<=7,(a,b,hole,mask))
print("Near-bipartite low-support cap verified over all subsets")
