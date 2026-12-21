import sys, itertools
from pysat.solvers import Cadical153
from pysat.card import CardEnc, EncType
from pysat.formula import IDPool
x=int(sys.argv[1]); B=int(sys.argv[2])
tri=list(itertools.combinations(range(x),3))
pool=IDPool()
X=lambda i,t: pool.id(('x',i,t))
cl=[]
for c in range(1<<(x-1)):
    red=[t for t in range(len(tri)) if all((c>>v)&1 for v in tri[t])]
    blu=[t for t in range(len(tri)) if all(not (c>>v)&1 for v in tri[t])]
    r=[pool.id(('r',c,i)) for i in range(5)]
    b=[pool.id(('b',c,i)) for i in range(5)]
    for i in range(5):
        cl.append([-r[i]]+[X(i,t) for t in red])
        cl.append([-b[i]]+[X(i,t) for t in blu])
    A=pool.id(('A',c)); Bv=pool.id(('B',c))
    sk=[pool.id(('s',c,k)) for k in range(5)]  # skip index k, others rb
    cl.append([A,Bv]+sk)
    for i in range(5): cl.append([-A,r[i]]); cl.append([-Bv,b[i]])
    for k in range(5):
        for i in range(5):
            if i!=k: cl.append([-sk[k],r[i]]); cl.append([-sk[k],b[i]])
allx=[X(i,t) for i in range(5) for t in range(len(tri))]
card=CardEnc.atmost(lits=allx,bound=B,vpool=pool,encoding=EncType.seqcounter)
s=Cadical153(bootstrap_with=cl+card.clauses)
# symmetry: vertex 0 in... skip
res=s.solve()
print(x,B,res)
if res:
    m=set(l for l in s.get_model() if l>0)
    for i in range(5): print(i,[tri[t] for t in range(len(tri)) if X(i,t) in m])
