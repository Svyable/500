# Independent exact integer controls; run normally and under -O.
from itertools import product

def need(ok, msg):
    if not ok:
        raise RuntimeError(msg)

rows = list(product(range(-4, 3), repeat=2))
n = 0
for a, b in product(rows, repeat=2):
    h1 = max(a[0], b[0]); h2 = max(a[1], b[1])
    h12 = max(sum(a), sum(b))
    if h1+h2-h12 <= 3:
        continue
    for c in rows:
        n += 1
        need(not (abs(c[0]-h1)<=1 and abs(c[1]-h2)<=1 and
                  abs(sum(c)-h12)<=1), (a,b,c))
need(n == 3528, n)
# Sharp strict-gap control: H(e1)=H(e2)=0, H(e1+e2)=-3.
need(max(0,-3)==0 and max(-3,0)==0 and abs(-2-(-3))==1, "3epsilon boundary")
# Coupled simplex y>=0, sum y<=5, x=1-y (D=4, epsilon=1).
# Every signed row has a sharp maximum and minimum at a simplex vertex;
# all integer interior controls obey the same exact bounds.
ys = [y for y in product(range(6), repeat=4) if sum(y)<=5]
cases=0
for R in product(range(-3,4),repeat=4):
    lo=min(0,*R); hi=max(0,*R)
    lower=sum(R)-5*hi; upper=sum(R)-5*lo
    scores=[sum(r*(1-y) for r,y in zip(R,Y)) for Y in ys]
    need(min(scores)==lower and max(scores)==upper, (R,lower,upper))
    cases += len(scores)
# At epsilon=0, one extra invisible dominated profile is not identified;
# exposed rows remain individually represented.
A=[(0,-3),(-3,0)]; B=A+[(-10,-10)]
for q in product(range(5),repeat=2):
    h=lambda X:max(sum(r*t for r,t in zip(p,q)) for p in X)
    need(h(A)==h(B),q)
print(f"PASS {n} anchor collision controls; {cases} simplex residual controls; sharp intervals, spare-profile and margin boundary")
