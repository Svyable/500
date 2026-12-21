import sys, itertools
from pysat.solvers import Cadical153
from pysat.card import CardEnc, EncType
from pysat.formula import IDPool
g=int(sys.argv[1]); k=int(sys.argv[2]); B=int(sys.argv[3])
n=g*k
E=[sum(1<<v for v in e) for e in itertools.combinations(range(n),5)]
gm=[sum(1<<(i*g+j) for j in range(g)) for i in range(k)]
pool=IDPool(start_from=len(E)+1)
cl=set()
# colorings with no all-red group (bit1=red); by complement symmetry, no-all-blue gives complementary colorings, same clause sets (mono symmetric)
def rec(i,c):
    if i==k:
        cl.add(tuple(kk+1 for kk,m in enumerate(E) if (c&m)==m or (c&m)==0)); return
    for sub in range(1<<g):
        if sub!=(1<<g)-1: rec(i+1,c|(sub<<(i*g)))
rec(0,0)
cl=[list(c) for c in cl]
print("clauses",len(cl),"vars",len(E),flush=True)
card=CardEnc.atmost(lits=list(range(1,len(E)+1)),bound=B,vpool=pool,encoding=EncType.seqcounter)
s=Cadical153(bootstrap_with=cl+card.clauses)
r=s.solve(); print(g,k,B,r,flush=True)
if r:
    m=s.get_model(); print([format(E[kk],'0%db'%n) for kk in range(len(E)) if m[kk]>0])
