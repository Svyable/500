"""Numerical evaluator for Profile.answer. SciPy/HiGHS is outside the proof.
All returned witnesses are rechecked on the original triple predicate.
"""
from itertools import product, combinations
from collections import defaultdict
from math import comb
import argparse

H = range(4)
P = list(product(range(3), repeat=4))

def legal(p, q, i):
    return (p[i] and q[i] and
            all(not p[j] or not q[j] or i == j for j in H) and
            (p[i] != 2 or q[i] == 1 and sum(q) == 1) and
            (q[i] != 2 or p[i] == 1 and sum(p) == 1))

tags = [(p,q,i) for p,q,i in product(P,P,H) if legal(p,q,i)]

def solve(m,n):
    if min(m,n) == 0:
        return []
    if m > n:
        return [(b,a,c) for a,b,c in solve(n,m)]
    if m == 1:
        if n == 1:
            return [(0,0,i) for i in H]
        return [(0,0,c) for c in [1,2,3]] + [(0,j,0) for j in range(1,n)]
    import numpy as np
    from scipy.optimize import milp, LinearConstraint, Bounds
    from scipy.sparse import lil_matrix
    # One nonnegative integer per legal tag and per side/profile.
    T = len(tags)
    N = T + 2*len(P)
    rows = []
    ub = []
    for d, bound in enumerate([m,n]):
        size = {p: T + len(P)*d + j for j,p in enumerate(P)}
        rows.append({idx:1 for idx in size.values()})
        ub.append(bound)
        slots = defaultdict(dict)
        for j,tag in enumerate(tags):
            slots[tag[d],tag[2]][j] = 1
        for (p,i), col in slots.items():
            col[size[p]] = -1 if p[i] == 1 else -m*n
            rows.append(col)
            ub.append(0)
    # Valid redundant cut from four_cap.
    rows.append({j:1 for j in range(T)})
    ub.append(6*(m+n)//5)
    A = lil_matrix((len(rows),N))
    for j,row in enumerate(rows):
        for col,v in row.items():
            A[j,col] = v
    res = milp(np.r_[-np.ones(T), np.zeros(N-T)], integrality=np.ones(N),
               bounds=Bounds(0,m*n), constraints=LinearConstraint(A.tocsr(),-np.inf,ub),
               options={'mip_rel_gap':0.0})
    if not res.success:
        raise RuntimeError(res.message)
    x = [round(v) for v in res.x]
    assert min(x)>=0 and max(x)<=m*n
    assert all(sum(v*x[j] for j,v in row.items())<=b for row,b in zip(rows,ub))
    if sum(x[:T]) <= m+n:
        return [(i,0,int(i!=0)) for i in range(m)] + [(0,j,2+int(j!=0)) for j in range(n)]
    labels = {}
    for d in [0,1]:
        pos = 0
        for j,p in enumerate(P):
            labels[d,p] = pos
            pos += x[T+d*len(P)+j]
    used = defaultdict(int)
    def put(d,p,i):
        if p[i]==2:
            return labels[d,p]
        used[d,p,i] += 1
        return labels[d,p]+used[d,p,i]-1
    return [(put(0,p,i),put(1,q,i),i) for (p,q,i),t in zip(tags,x) for _ in range(t)]

def check(m,n,words):
    assert all(0<=a<m and 0<=b<n and c in H for a,b,c in words)
    assert len(set(words)) == len(words)
    for triple in combinations(words,3):
        assert any(len(set(col))==3 for col in zip(*triple)), triple

if __name__=='__main__':
    parser = argparse.ArgumentParser()
    parser.add_argument('m',type=int)
    parser.add_argument('n',type=int)
    parser.add_argument('--show',action='store_true')
    args = parser.parse_args()
    if min(args.m,args.n)<0:
        parser.error('alphabet sizes must be nonnegative')
    words=solve(args.m,args.n)
    check(args.m,args.n,words)
    print(len(words),'words,',comb(len(words),3),'triples verified')
    if args.show:
        print(words)
