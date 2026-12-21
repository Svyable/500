import sys, itertools
from pysat.solvers import Cadical153
from pysat.card import CardEnc, EncType
from pysat.formula import IDPool
B=int(sys.argv[1])
E=[sum(1<<v for v in e) for e in itertools.combinations(range(10),5)]
pool=IDPool(start_from=len(E)+1)
cl=[]
for c in range(1<<10):
    noRR=all(not(((c>>i)&1) and ((c>>(i+5))&1)) for i in range(5))
    noBB=all(((c>>i)&1) or ((c>>(i+5))&1) for i in range(5))
    if noRR or noBB:
        cl.append([k+1 for k,m in enumerate(E) if (c&m)==m or (c&m)==0])
card=CardEnc.atmost(lits=list(range(1,len(E)+1)),bound=B,vpool=pool,encoding=EncType.seqcounter)
s=Cadical153(bootstrap_with=cl+card.clauses)
r=s.solve(); print(B,r)
if r:
    m=s.get_model(); print([bin(E[k]) for k in range(len(E)) if m[k]>0])
