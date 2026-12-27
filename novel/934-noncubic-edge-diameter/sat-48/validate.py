# Completeness check of the case split + symmetry breaking (encoding A, far clauses removed):
# take actual cubic graphs of each girth class, relabel them by the written WLOG procedure
# (BFS from a root on a shortest cycle, children ordered along the cycle), fix every edge
# variable, and ask the solver whether the remaining clauses (degree, distance, BFS order,
# case forcing) are satisfiable.  Every such query must be SAT.
import sys, random, itertools, networkx as nx
from pysat.formula import CNF
from pysat.solvers import Solver
n=32
def load_graph(amap,out):
    m=set()
    for line in open(out):
        if line.startswith('v'): m|={int(x) for x in line.split()[1:] if int(x)>0}
    return nx.Graph([(int(i),int(j)) for v,i,j in (l.split() for l in open(amap)) if int(v) in m])
def shortest_cycle_through(G,r,k):
    # a k-cycle through r, as list [r,c1,...,c_{k-1}]
    for path in nx.all_simple_paths(G,r,r,cutoff=k) if False else []: pass
    def dfs(p):
        if len(p)==k:
            return p if G.has_edge(p[-1],r) else None
        for w in G[p[-1]]:
            if w not in p:
                q=dfs(p+[w])
                if q: return q
        return None
    return dfs([r])
def canon(G,cyc,rng):
    pref={}
    if cyc:
        k=len(cyc); c=cyc
        pref[c[0]]=[c[1],c[-1]]
        # walk both arms toward the far side
        L=[c[i] for i in range(1,k)]
        for i in range(1,(k+1)//2):
            a=c[i]; b=c[k-i]
            if i+1<=k-i-1: pref.setdefault(a,[]).append(c[i+1])
            if k-i-1>=i+1 and c[k-i-1]!=c[i+1]: pref.setdefault(b,[]).append(c[k-i-1])
    lab={cyc[0] if cyc else rng.choice(list(G)):0}; order=[next(iter(lab))]; i=0
    while i<len(order):
        u=order[i]; i+=1
        new=[w for w in G[u] if w not in lab]; rng.shuffle(new)
        p=[w for w in pref.get(u,[]) if w in new]
        new=p+[w for w in new if w not in p]
        for w in new: lab[w]=len(lab); order.append(w)
    return nx.relabel_nodes(G,lab)
def check(case,G,cnf,amap,rng):
    g=nx.girth(G)
    k={'g3':3,'g4':4,'g5':5,'g6c':6,'g7':None}[case]
    cyc=None
    if k:
        roots=[r for r in G if shortest_cycle_through(G,r,k)]
        r=rng.choice(roots); cyc=shortest_cycle_through(G,r,k)
    H=canon(G,cyc,rng)
    E={(min(a,b),max(a,b)) for a,b in H.edges()}
    assum=[ v if (i,j) in E else -v for (v,i,j) in amap]
    with Solver(name='cadical153',bootstrap_with=cnf.clauses) as s:
        return s.solve(assumptions=assum)
rng=random.Random(int(sys.argv[2]) if len(sys.argv)>2 else 1)
case=sys.argv[1]; trials=int(sys.argv[3]) if len(sys.argv)>3 else 10
cnf=CNF(from_file=f'cnf/32_{case}_ctrl.cnf')
amap=[tuple(map(int,l.split())) for l in open(f'cnf/32_{case}_ctrl.amap')]
want={'g3':(3,3),'g4':(4,4),'g5':(5,5),'g6c':(6,6),'g7':(7,99)}[case]
pool=[]
for f in ['cnf/32_g5_ctrl','cnf/32_g6c_ctrl','cnf/32_g7_ctrl']:
    G=load_graph(f+'.amap',f+'.out'); pool.append(G)
ok=bad=0; t=0
while ok+bad<trials and t<100000:
    t+=1
    if case in('g3','g4','g5') and rng.random()<0.9:
        G=nx.random_regular_graph(3,n,seed=rng.randrange(1<<30))
        if not nx.is_connected(G): continue
    else:
        G=rng.choice(pool)
        perm=list(G); rng.shuffle(perm); G=nx.relabel_nodes(G,dict(zip(list(G),perm)))
    if not (want[0]<=nx.girth(G)<=want[1]): continue
    if check(case,G,cnf,amap,rng): ok+=1
    else: bad+=1; print('FAIL',case,sorted(G.edges()))
print(case,'trials',ok+bad,'SAT',ok,'UNSAT',bad)
