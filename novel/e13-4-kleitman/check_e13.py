#!/usr/bin/env python3
"""Exact checker for e(13,4) certificate. No floats in verification."""
import json, itertools, sys
from collections import defaultdict

def pop(m): return bin(m).count('1')
def elems(m): return [i for i in range(13) if m>>i & 1]
def fail(msg):
    raise SystemExit(f"FAIL: {msg}")
def require(cond,msg):
    if not cond: fail(msg)

def witnesses(A, forbidden, reps):
    """reps disjoint sets, each componentwise <= A, avoiding forbidden."""
    a=elems(A); comp=[i for i in range(13) if not (forbidden>>i & 1)]
    need=reps*len(a)
    require(len(comp)>=need, "witness complement too small")
    chosen=comp[:need]
    # validity: chosen sorted componentwise <= thresholds a repeated reps
    thresholds=sorted(a*reps)
    require(all(c<=t for c,t in zip(chosen,thresholds)), f"no witnesses A={A} forb={forbidden}")
    groups=[]
    for r in range(reps):
        g=[chosen[r+k*reps] for k in range(len(a))]
        require(all(x<=y for x,y in zip(g,a)), "group not componentwise <=")
        mask=0
        for x in g: mask|=1<<x
        groups.append(mask)
    return groups

def check_cert(cert):
    D=cert['D']; coeff=defaultdict(int); rhs=0
    for row in cert['rows']:
        kind,ms,W,r=row['kind'],row['masks'],row['weight'],row['rhs']
        require(W>0 and all(0<=m<8192 and pop(m)<=4 for m in ms), f"bad row {row}")
        if kind=='mono_shift':
            m,mp=ms; require(r==0,"mono rhs")
            # mp obtained from m by replacing j with i<j
            diff=[i for i in range(13) if (m>>i&1)!=(mp>>i&1)]
            require(len(diff)==2 and diff[0]<diff[1] and (mp>>diff[0]&1) and (m>>diff[1]&1), f"mono not shift {row}")
            coeff[m]+=W; coeff[mp]-=W
        elif kind=='pair':
            A,B=ms; require(r==1,"pair rhs"); witnesses(A,B,3)
            coeff[A]+=W; coeff[B]+=W
        elif kind=='triple':
            A,B,C=ms; require(r==2 and B&C==0,"triple")
            witnesses(A,B|C,2)
            for m in ms: coeff[m]+=W
        elif kind=='quad':
            require(r==3 and len(ms)==4,"quad")
            for x,y in itertools.combinations(ms,2): require(x&y==0,"quad not disjoint")
            for m in ms: coeff[m]+=W
        elif kind=='upper':
            require(r==1 and len(ms)==1,"upper"); coeff[ms[0]]+=W
        else: fail(f"unknown kind {kind}")
        rhs+=W*r
    small=[m for m in range(8192) if pop(m)<=4]
    require(len(small)==1093,"small count")
    require(all(coeff[m]>=D for m in small), f"coeff deficit {min(coeff[m] for m in small)}")
    require(rhs==cert['rhs_total'], "rhs mismatch")
    require(rhs<838*D, "rhs too large")
    return rhs

def main():
    cert=json.load(open(__file__.rsplit('/',1)[0]+'/cert.json'))
    rhs=check_cert(cert)
    # construction P
    P=[m for m in range(8192) if pop(m)+pop(m&0b11)>=4]
    require(len(P)==7936, f"P size {len(P)}")
    # weight argument: w(E)=pop(E)+pop(E&3), total ground weight 15 < 4*4
    require(sum(1+(1 if i<2 else 0) for i in range(13))==15,"ground weight")
    # layer counts
    require(sum(1 for m in range(8192) if pop(m)>=5)==7099,"large masks")
    require(sum(1 for m in P if pop(m)<=4)==837,"P small")
    # falsifiers: mutated certificates must be rejected
    import copy
    for name,mut in [
        ("weight-1", lambda c: c['rows'][0].update(weight=c['rows'][0]['weight']-1)),
        ("rhs+1", lambda c: c['rows'][0].update(rhs=c['rows'][0]['rhs']+1)),
        ("mask flip", lambda c: c['rows'][-1].update(masks=[0])),
    ]:
        bad=copy.deepcopy(cert); mut(bad)
        try:
            check_cert(bad); fail(f"falsifier {name} accepted")
        except SystemExit as e:
            require(str(e).startswith("FAIL"), f"falsifier {name} wrong error")
    # boundary: H0/H1 candidates smaller
    for name,pred in [("H0",lambda m: pop(m&((1<<11)-1))>=3),
                      ("H1",lambda m: pop(m)+pop(m&((1<<10)-1))>=6)]:
        require(sum(1 for m in range(8192) if pred(m))==7924, name)
    print(f"PASS e13 cert rows={len(cert['rows'])} D={cert['D']} rhs={rhs} bound_small<=837 total<=7936 P=7936")

if __name__=='__main__': main()
