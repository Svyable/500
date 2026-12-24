"""Audit |P_q| = 2^(5q+1) - D(q) for the three-marked-point family (bits 0,1,2 weight 2)."""
from math import comb
def D(m):
    n = 5*m + 1
    return sum(comb(3, j) * sum(comb(n-3, k) for k in range(m-2*j+1)) for j in range(4))
def P(m): return 2**(5*m+1) - D(m)
def brute(m):
    return sum(1 for x in range(2**(5*m+1)) if bin(x).count('1') + bin(x & 7).count('1') >= m+1)
for m in (1, 2, 3):
    assert P(m) == brute(m), m
assert P(3) == 65116 and P(4) == 2092585   # e(16,5), e(21,5) in this repo
for m in range(3, 9):
    print(f"q={m} n={5*m+1} |P_q|={P(m)} omitted={D(m)}")
print("count audit passed")
