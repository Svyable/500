from itertools import combinations_with_replacement
from math import isqrt

def payout(xs):
    def best(sign):
        opt = []
        for i, x in enumerate(xs):
            opt.append(x + max((v for y,v in zip(xs,opt) if sign*(x-y)>=0),default=0))
        return max(opt)
    return max(best(1),best(-1))

count = 0
for k in range(1, 14):
    C = k*(k-1)//2
    B = (2*k*(k+1)+3)*(C+k)
    for r in range(k*k):
        s = isqrt(r-1)+1 if r else 0
        cells = sorted((i+j,i,j) for i in range(k) for j in range(k))
        extra = set(sorted(((i,j) for _,i,j in cells if i>=k-s and j<s),
                           key=lambda p:(-p[0],p[1]))[:r])
        for order in (cells,sorted(cells,key=lambda p:(p[0],p[2]))):
            xs = [B+i-j+((i,j) in extra) for _,i,j in order]
            assert sum(xs) == k*k*B+r
            assert payout(xs) == k*B+C+s
            count += 1
print(count, "attaining sequences")
for k in range(1,9):
    for a in combinations_with_replacement(range(k+1),8):
        q,t = divmod(sum(a),k)
        assert sum(x*x for x in a) <= q*k*k+t*t
# Small B cannot be discarded. The formula would give 5.
assert payout([2,1,1,2]) == 4

# Exhaust every ordered weak composition through 48 and every triple cap through 28.
from itertools import combinations
best = {}
longest = {}
seen = 0
for n in range(49):
    best[n] = n
    for i,j,l in combinations(range(n+3), 3):
        x = (i,j-i-1,l-j-1,n+2-l)
        assert min(x) >= 0 and sum(x) == n
        seen += 1
        score = payout(x)
        best[n] = min(best[n],score)
        if any(a<=b<=c or a>=b>=c for a,b,c in combinations(x,3)):
            longest[score] = max(longest.get(score,0),n)
    q,r = divmod(n,4)
    formula = 2*q+1+(0,1,2,2)[r]
    assert best[n] == {0:0,1:1,2:2,6:4}.get(n,formula)
for cap in range(1,29):
    assert max(longest.get(t,0) for t in range(cap+1)) == (5*cap-2)//3
print(seen, "ordered four-pile allocations, all totals through 48")
