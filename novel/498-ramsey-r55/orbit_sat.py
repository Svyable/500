#!/usr/bin/env python3
"""Order-3 orbit SAT encoder for Atlas #498 (see README.md).

Requires python-sat (pip install python-sat); NOT part of CI.
Usage: python3 orbit_sat.py N cadical|glucose|minisat
Clauses: forbid monochromatic K5 on every 5-subset, in orbit variables
(330 at n=45, 287 at n=42), plus degree window [n-25,24] (from the
published R(4,5)=25, search pruning only), z-sorted orbit symmetry
breaking, and phase-gauge canonicalisation against orbit 0.
Recorded runs at n=42 and n=45: UNKNOWN at 240 s.  A timeout is not
UNSAT and not a bound.  Positive control at n=30: SAT, mono 0.
"""
import itertools, sys, time, json
from pysat.solvers import Cadical153, Glucose3, Minisat22
from pysat.card import CardEnc, EncType

def build(n):
    k=n//3; f=n-3*k
    verts=[(i,p) for i in range(k) for p in range(3)]+[(k+t,3) for t in range(f)]
    var_id={}
    def var(key):
        if key not in var_id: var_id[key]=len(var_id)+1
        return var_id[key]
    def edge_var(u,v):
        (i,p),(j,q)=u,v
        if p<3 and q<3:
            if i==j: return var(('z',i))
            if i<j: return var(('e',i,j,(q-p)%3))
            return var(('e',j,i,(p-q)%3))
        if p==3 and q==3:
            a,b=sorted([i,j]); return var(('ff',a,b))
        if p==3: return var(('f',i,j))
        return var(('f',j,i))
    for a,b in itertools.combinations(range(n),2): edge_var(verts[a],verts[b])
    clauses=set()
    for S in itertools.combinations(range(n),5):
        vs=tuple(sorted({edge_var(verts[a],verts[b]) for a,b in itertools.combinations(S,2)}))
        clauses.add(tuple(-v for v in vs)); clauses.add(vs)
    clauses=[list(c) for c in clauses]
    nvars=len(var_id)
    # symmetry: z sorted nonincreasing, z0=1 (orbit perm + complement)
    clauses.append([var_id[('z',0)]])
    for i in range(k-1): clauses.append([-var_id[('z',i+1)], var_id[('z',i)]])
    # phase gauge vs orbit 0: canonical patterns 000,001,011,111 for (e0,e1,e2)
    for i in range(1,k):
        e=[var_id[('e',0,i,d)] for d in range(3)]
        for pat in [(0,1,0),(1,0,0),(1,0,1),(1,1,0)]:
            clauses.append([(-e[t] if pat[t] else e[t]) for t in range(3)])
    # degree window: red deg in [n-1-24, 24] from R(4,5)=25 (published, used only as search pruning)
    lo,hi=n-1-24,24
    top=nvars
    for i in range(k):
        lits=[]
        # internal: 2 copies of z_i -> use copy var
        top+=1; zc=top
        clauses.append([-zc,var_id[('z',i)]]); clauses.append([zc,-var_id[('z',i)]])
        lits += [var_id[('z',i)], zc]
        for j in range(k):
            if j==i: continue
            for d in range(3):
                lits.append(var_id[('e',min(i,j),max(i,j),d)])
        for t in range(f): lits.append(var_id[('f',k+t,i)])
        assert len(lits)==n-1, (len(lits),n)
        enc=CardEnc.atleast(lits=lits,bound=lo,top_id=top,encoding=EncType.seqcounter)
        clauses+=enc.clauses; top=enc.nv
        enc=CardEnc.atmost(lits=lits,bound=hi,top_id=top,encoding=EncType.seqcounter)
        clauses+=enc.clauses; top=enc.nv
    print(f"n={n} k={k} f={f} core_vars={nvars} total_vars={top} clauses={len(clauses)} deg=[{lo},{hi}]",flush=True)
    return verts,var_id,edge_var,clauses

def main():
    n=int(sys.argv[1]); solver_name=sys.argv[2] if len(sys.argv)>2 else 'cadical'
    verts,var_id,edge_var,clauses=build(n)
    Solver={'cadical':Cadical153,'glucose':Glucose3,'minisat':Minisat22}[solver_name]
    s=Solver()
    for c in clauses: s.add_clause(c)
    t0=time.time(); res=s.solve()
    print(f"RESULT n={n} solver={solver_name} sat={res} time={time.time()-t0:.1f}s stats={s.accum_stats()}",flush=True)
    if res:
        model=set(s.get_model()); rows=[]
        for a in range(n):
            mask=0
            for b in range(n):
                if a!=b and edge_var(verts[a],verts[b]) in model: mask|=1<<b
            rows.append(mask)
        mono=sum(1 for S in itertools.combinations(range(n),5)
                 if len({(rows[a]>>b)&1 for a,b in itertools.combinations(S,2)})==1)
        print("mono",mono); print(json.dumps(rows))
        open(f"/tmp/r498_orbit_sol_{n}.json","w").write(json.dumps({"n":n,"rows":rows}))
if __name__=="__main__": main()
