"""Generate untrusted DIMACS/LRAT data; the Lean kernel verifies every certificate.
The exact threshold statements and final bound live in committed Lean files.
"""
from itertools import combinations, product
from math import prod,lcm
from pathlib import Path
from subprocess import run,check_output
import json,os,shutil
P=[2,3,5,7]
K=[4,3,2,2]
T=[6,12,15,20,28,30,35,36,40,45,56,60,72,84,90,105,120,126]
D=sorted(prod(p**i for p,i in zip(P,z)) for z in product(*(range(e) for e in K)))
L=lcm(*D); W=[L//d for d in D]; index={w:i for i,w in enumerate(W)}
E=[]
for k in range(2,5):
    for ix in combinations(range(len(D)),k):
        j=index.get(sum(W[i] for i in ix))
        if j is not None:
            E.append(tuple(sorted((j,)+ix)))
minimal=[]
for e in sorted(set(E),key=lambda e:(len(e),e)):
    if not any(set(q).issubset(e) for q in minimal): minimal.append(e)
folder=Path('ladder4,3,2,2'); folder.mkdir(exist_ok=True)
solver=Path(check_output(['lean','--print-prefix'],text=True).strip())/'bin'/'cadical'
if not solver.exists(): raise RuntimeError('Expected Lean-bundled CaDiCaL')
records=[]
for r,t in enumerate(T,1):
    n=sum(x<=t for x in D)
    es=[e for e in minimal if max(e)<n]
    clauses=[[i+1 for i in e] for e in es]
    def v(i,j):return n+i*r+j
    for i in range(n):
        clauses.append([-i-1,v(i+1,1)])
        clauses.extend([-v(i,j),v(i+1,j)] for j in range(1,r+1))
        clauses.extend([-i-1,-v(i,j-1),v(i+1,j)] for j in range(2,r+1))
    clauses.append([-v(n,r)])
    prev=[(sum(x<=old for x in D),j) for j,old in enumerate(T[:r-1],1)]
    clauses.extend([v(i,j)] for i,j in prev)
    if prev: clauses.extend([-i-1] for i in range(prev[-1][0],n))
    cnf,lrat=folder/f't{r}.cnf',folder/f't{r}.lrat'
    cnf.write_text(f'p cnf {v(n,r)} {len(clauses)}\n'+'\n'.join(' '.join(map(str,L))+' 0' for L in clauses)+'\n')
    result=run([str(solver),'--lrat=true','--no-binary','--plain',str(cnf),str(lrat)],capture_output=True,timeout=120)
    if result.returncode!=20:raise RuntimeError(f'UNSAT certificate missing for threshold {r}')
    print(f'{r}: {t}, {len(clauses)} clauses',flush=True)
    records.append(dict(n=n,r=r,t=t,edges=es,clauses=clauses,file=str(lrat)))
    (Path('mathlib')/f'MLcert{r}.lean').write_text(f'''/-
Copyright 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RawLRATMacro
namespace Erdos301.MLcert{r}
set_option maxHeartbeats 0
set_option maxRecDepth 100000
raw_lrat proof (include_str "../ladder4,3,2,2/t{r}.cnf") (include_str "../ladder4,3,2,2/t{r}.lrat")
#print axioms proof
end Erdos301.MLcert{r}
''')
(folder/'data.json').write_text(json.dumps(dict(D=D,T=T,cert=records,P=P,K=K)))
