"""Independent integer evaluations. Keys (deleted edges, open order).
This script neither needs nor calls Lean. Its positive discrepancies are
witnesses, while the equal evaluations alone cannot certify equality."""
from collections import defaultdict
from functools import cache
from math import comb

def node(*cs):
    return tuple(sorted(cs))

def grow(a,b):
    return node(node(a,a),node(b,b)), node(node(a,b),node(b,a))

def order(t):
    return 1 + sum(map(order,t))

def evaluate(name,weight,limit=15):
    @cache
    def visit(t):
        d = {(0,1):1}
        for child in t:
            out = defaultdict(int)
            for (i,x),u in d.items():
                for (j,y),v in visit(child).items():
                    if i+j > limit:
                        continue
                    out[i+j,x+y] += u*v
                    if i+j < limit:
                        out[i+j+1,x] += u*v*weight(y)
            d = out
        return d
    def unroot(t):
        a = [0]*(limit+1)
        for (j,r),v in visit(t).items():
            a[j] += v*weight(r)
        return a
    a,b = node(node(),node()),node(node(node()))
    for n in range(1,4):
        a,b = grow(a,b)
        m = 2**(n+1)-2
        N = (m+2)**2-1
        assert a != b and order(a) == order(b) == N
        assert all(2*order(x)<N for t in (a,b) for x in t)
        x,y = unroot(a),unroot(b)
        assert x[:m+1] == y[:m+1]
        if name == 'constant':
            assert x == y == [comb(N-1,i) for i in range(limit+1)]
        if name == 'order':
            assert x[m+1]-y[m+1] == {15:-18,63:-648,255:-839808}[N]
        print(name, N, m, x[m+1]-y[m+1],flush=True)

evaluate('constant', lambda i:1)
evaluate('order', lambda i:i)
evaluate('quadratic', lambda i:i*i+3*i+1)
evaluate('twos', lambda i:int(i==2)+1)
