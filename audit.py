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
