#!/usr/bin/env python3
"""Erdős 934, n=32, girth>=7, C9-rooted completion search.

Exact integer search, NOT a Lean certificate.  Requires independent
C9-free bound (CCJK arXiv:2103.11898v2 Theorem 10) to exclude C9-free
graphs.  The input problem is actual cubic simple graph no-far edges.
All labels are coordinate names, not assumed graph automorphisms.
"""
from itertools import combinations
from math import comb
import json

N = 32
ALL = (1 << N) - 1
B = lambda i: 1 << i

def need(ok, why):
    if not ok:
        raise RuntimeError(why)

def members(m):
    while m:
        x = m & -m
        yield x.bit_length() - 1
        m ^= x

def mask(xs):
    m = 0
    for x in xs:
        m |= B(x)
    return m

def reach(a, x, r):
    for _ in range(r):
        y = x
        for i in members(x):
            y |= a[i]
        if y == x:
            break
        x = y
    return x

def adjacency(e):
    a = [0] * N
    for x,y in e:
        a[x] |= B(y)
        a[y] |= B(x)
    return a

def edges(a):
    for i in range(N):
        for j in members(a[i] >> (i+1)):
            yield i,j+i+1

def girth7(a):
    for i,j in list(edges(a)):
        a[i] ^= B(j); a[j] ^= B(i)
        okay = not (reach(a,B(i),5) & B(j))
        a[i] |= B(j); a[j] |= B(i)
        if not okay:
            return False
    return True

def nofar(a):
    es = tuple(edges(a))
    return all(not any((far & B(x)) and (far & B(y)) for x,y in es)
               for i,j in es for far in [ALL ^ reach(a,B(i)|B(j),3)])

def cycle_pair(i,d):
    return i,(i+d)%9

def sets_for_mask(m,d):
    return [cycle_pair(i,d) for i in members(m)]

def canonical_masks():
    # Reflection shifts the direct edge index by -4, a rotation.
    for m in range(512):
        orbit = [mask((s*i+r)%9 for i in members(m))
                 for s in (-1,1) for r in range(9)]
        if m == min(orbit):
            yield m

def use(cap, ps):
    z = cap[:]
    for p in ps:
        for i in p:
            z[i] -= 1
    return z if min(z)>=0 else None

def configurations():
    # Fixed cycle c0..c8, distinct spokes x0..x8 because girth>=7.
    # Each spoke-to-spoke edge uses step4; adjacent child pair step3/4;
    # any child triple uses one of three equally spaced residue classes.
    # Root (ci,xi) vs opposite cycle edge forces i incident to A or B.
    for a_mask in canonical_masks():
        A = sets_for_mask(a_mask,4)
        cap = use([2]*9,A)
        if cap is None:
            continue
        unpaid = 511 ^ mask(i for p in A for i in p)
        for b_mask in range(512):
            if a_mask & b_mask:
                continue
            BB = sets_for_mask(b_mask,4)
            if unpaid & ~mask(i for p in BB for i in p):
                continue
            cap2 = use(cap,BB)
            if cap2 is None:
                continue
            for c_mask in range(512):
                C = sets_for_mask(c_mask,3)
                cap3 = use(cap2,C)
                if cap3 is None:
                    continue
                # Dist3 pair labels cannot repeat inside a triple.
                for d_mask in range(8):
                    D = [(i,i+3,i+6) for i in members(d_mask)]
                    dc = mask(i for t in D for i in t)
                    if any((dc & B(i)) for i in members(c_mask)):
                        continue
                    cap4 = use(cap3,D)
                    if cap4 is None:
                        continue
                    Y = BB+C+D+[(i,) for i in range(9) for _ in range(cap4[i])]
                    if len(Y)>14:
                        continue
                    Y += [()]*(14-len(Y))
                    E = [(i,(i+1)%9) for i in range(9)]
                    E += [(i,i+9) for i in range(9)]
                    E += [(i+9,j+9) for i,j in A]
                    E += [(18+k,i+9) for k,p in enumerate(Y) for i in p]
                    yield A,Y,E

def twin_options(a,cand,r,u):
    # Only actual exact open-neighborhood twins with identical residual
    # degree and compatible candidate masks can be exchanged.  This is
    # an automorphism of the PARTIAL graph fixing u, not of unknown final.
    classes = {}
    for v in members(cand[u]):
        key=(r[v],a[v],cand[v]|B(v))
        classes.setdefault(key,[]).append(v)
    groups=list(classes.values())
    def go(i,k,chosen):
        if k<0:
            return
        if i==len(groups):
            if k==0:
                yield chosen
            return
        grp=groups[i]
        for j in range(min(k,len(grp))+1):
            yield from go(i+1,k-j,chosen+grp[:j])
    return go(0,r[u],[])

stats = dict(nodes=0,leaves=0,prune_degree=0,prune_far=0,prune_girth=0)
def search(a,r):
    stats["nodes"]+=1
    active = mask(i for i,x in enumerate(r) if x)
    if not active:
        stats["leaves"]+=1
        return a if nofar(a) else None
    cand=[0]*N
    for i in members(active):
        cand[i]=active & ~reach(a,B(i),5)
    es=tuple(edges(a))
    while True:
        if any(cand[i].bit_count()<r[i] for i in members(active)):
            stats["prune_degree"]+=1
            return None
        sup=[a[i]|cand[i] for i in range(N)]
        ndry=False
        for i,j in es:
            far=ALL^reach(sup,B(i)|B(j),3)
            if any((far&B(x)) and (far&B(y)) for x,y in es):
                stats["prune_far"]+=1
                return None
            for x in members(far & active):
                nxt=cand[x]&~far
                if nxt!=cand[x]:
                    cand[x]=nxt
                    ndry=True
        if not ndry:
            break
    u=min(members(active),key=lambda i:(comb(cand[i].bit_count(),r[i]),i))
    for vs in twin_options(a,cand,r,u):
        aa=a[:]; rr=r[:]
        ok=True
        for v in vs:
            if reach(aa,B(u),5)&B(v):
                ok=False
                break
            aa[u]|=B(v);aa[v]|=B(u)
            rr[u]-=1;rr[v]-=1
        if not ok:
            stats["prune_girth"]+=1
            continue
        need(rr[u]==0 and min(rr)>=0,"degree branching")
        w=search(aa,rr)
        if w is not None:
            return w
    return None

def main():
    total=valid=0
    # Verify both predicate controls rather than trusting a vacuous search.
    c9=[(i,(i+1)%10) for i in range(10)]
    need(girth7(adjacency(c9)) and not nofar(adjacency(c9)),
         "ten-cycle control: opposite edges must be far")
    for A,Y,E in configurations():
        total+=1
        a=adjacency(E)
        if not girth7(a):
            continue
        valid+=1
        r=[3-x.bit_count() for x in a]
        need(all(x==0 for x in r[:18]) and min(r)>=0,
             "core frame degree certificate")
        w=search(a,r)
        if w is not None:
            raise RuntimeError(f"actual witness found: {list(edges(w))}")
    need(total==5158 and valid==1043,"configuration count")
    print(json.dumps(dict(configurations=total,girth_survivors=valid,**stats),sort_keys=True))
if __name__=="__main__":
    main()
