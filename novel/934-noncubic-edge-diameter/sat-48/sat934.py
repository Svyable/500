import sys, itertools, time
from pysat.formula import CNF, IDPool
from pysat.card import CardEnc, EncType
from pysat.solvers import Solver

def build(n, extra=None, nofar=True):
    pool=IDPool(); cl=[]
    A=lambda i,j: pool.id(('a',min(i,j),max(i,j)))
    V=range(n)
    for i in V:
        lits=[A(i,j) for j in V if j!=i]
        enc=CardEnc.equals(lits=lits,bound=3,vpool=pool,encoding=EncType.seqcounter)
        cl+=enc.clauses
    # D2(i,j): dist<=2 (i!=j)
    D2=lambda i,j: pool.id(('d2',min(i,j),max(i,j)))
    D3=lambda i,j: pool.id(('d3',min(i,j),max(i,j)))
    for i,j in itertools.combinations(V,2):
        sup=[A(i,j)]
        for k in V:
            if k in (i,j): continue
            p=pool.id(('p',min(i,j),max(i,j),k))
            cl.append([-p,A(i,k)]); cl.append([-p,A(k,j)])
            sup.append(p)
        cl.append([-D2(i,j)]+sup)
    for i,j in itertools.combinations(V,2):
        sup=[D2(i,j)]
        for k in V:
            if k in (i,j): continue
            # walk i-k then dist<=2 k..j, or i..k dist<=2 then k-j ; symmetric enough use both
            q=pool.id(('q',i,j,k))
            cl.append([-q,A(i,k)]); cl.append([-q,D2(k,j)])
            q2=pool.id(('q2',i,j,k))
            cl.append([-q2,A(j,k)]); cl.append([-q2,D2(k,i)])
            sup+= [q,q2]
        cl.append([-D3(i,j)]+sup)
    # no far pair
    for a,b,c,d in (itertools.permutations(V,4) if nofar else []):
        if a<b and c<d and (a,b)<(c,d):
            cl.append([-A(a,b),-A(c,d),D3(a,c),D3(a,d),D3(b,c),D3(b,d)])
    # BFS symmetry breaking
    P=lambda v,u: pool.id(('par',v,u))
    for v in range(1,n):
        lits=[]
        for u in range(v):
            pv=P(v,u); lits.append(pv)
            cl.append([-pv,A(u,v)])
            for w in range(u): cl.append([-pv,-A(w,v)])
            cl.append([pv,-A(u,v)]+[A(w,v) for w in range(u)])
        cl.append(lits)
        if v+1<n:
            for u in range(v):
                for w in range(u):
                    cl.append([-P(v,u),-P(v+1,w)])
    if extra: cl+=extra(pool,A)
    return pool,cl,A

if __name__=='__main__':
    n=int(sys.argv[1]); solver=sys.argv[2] if len(sys.argv)>2 else 'cadical153'
    pool,cl,A=build(n)
    print('vars',pool.top,'clauses',len(cl),flush=True)
    t=time.time()
    with Solver(name=solver,bootstrap_with=cl) as s:
        r=s.solve()
        print('result',r,time.time()-t,flush=True)
        if r:
            m=set(l for l in s.get_model() if l>0)
            E=[(i,j) for i in range(n) for j in range(i+1,n) if A(i,j) in m]
            print('EDGES',E)
