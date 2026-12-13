"""LP generates a candidate dual; check.py independently certifies all rows.
Run in this directory after compiling pair_heads.cpp and separate.cpp.
"""
import numpy as np, scipy.sparse as sp, scipy.optimize as so
import itertools as it, math, subprocess,json
from fractions import Fraction

P=list(it.combinations(range(21),4))
I={p:i for i,p in enumerate(P)}
cnt=np.array([math.comb(24-p[-1],4) for p in P])
rhs=[];kinds=[];inds=[];vals=[];rs=[]
def add(kind,ids,coeff,b):
    n=len(rhs);kinds.append(kind);inds.append(tuple(ids));vals.append(tuple(coeff))
    rhs.append(b);rs.extend([n]*len(ids))
for p in P:
    for k in range(4):
        q=list(p);q[k]+=1;q=tuple(q)
        if q in I:add('S',(I[p],I[q]),(-1,1),0)
for a,b in np.loadtxt('pair_heads.txt',dtype=int):add('P',(a,b),(1,1),1)
seen=set()
for step in range(15):
    A=sp.coo_matrix((np.concatenate(vals),(rs,np.concatenate(inds))),shape=(len(rhs),len(P))).tocsr()
    opt=so.linprog(-cnt,A_ub=A,b_ub=rhs,bounds=(0,1),method='highs',options={'time_limit':60})
    if not opt.success:raise SystemExit(opt.message)
    print(step,-opt.fun,len(rhs),flush=True)
    if abs(-opt.fun-591261)<1e-5:
        fr=[Fraction(float(x)).limit_denominator(10000) for x in -opt.ineqlin.marginals]
        D=math.lcm(*(f.denominator for f in fr))
        if D.bit_length()>=50:raise SystemExit('denominator too large')
        cert={'D':D,'rows':[{'kind':k,'pats':[P[i] for i in ix],'weight':int(f*D)}
                             for k,ix,f in zip(kinds,inds,fr) if f>0]}
        json.dump(cert,open('certificate.json','w'),separators=(',',':'))
        break
    res=subprocess.run(['./separate'],input='\n'.join(map(str,opt.x)).encode(),capture_output=True,check=True)
    print(res.stderr.decode().strip(),flush=True)
    if not res.stdout:raise SystemExit('no violated rows before target')
    for line in res.stdout.decode().splitlines():
        t=tuple(sorted(map(int,line.split())))
        if t not in seen:seen.add(t);add('M',t,(1,1,1),2)
else:raise SystemExit('no certificate generated')
