"""Audit |P2_q| for the two-marked-point family on 5q+2 points (bits 0,1 weight 2),
and that it beats the doubled 5q+1 extremizer."""
from math import comb
def P(n, m, L):
    return sum(comb(L, j) * comb(n-L, k) for j in range(L+1) for k in range(n-L+1) if k + 2*j >= m+1)
def brute(m):
    return sum(1 for x in range(2**(5*m+2)) if bin(x).count('1') + bin(x & 3).count('1') >= m+1)
for m in (1, 2):
    assert P(5*m+2, m, 2) == brute(m), m
for m in range(1, 9):
    a, b = P(5*m+2, m, 2), 2*P(5*m+1, m, 3)
    assert a > b
    print(f"q={m} n={5*m+2} |P2_q|={a} omitted={2**(5*m+2)-a} doubled-5q+1={b}")
print("count audit passed")
