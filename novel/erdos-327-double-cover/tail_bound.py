"""Certified additional omissions beyond the matching cutoff."""
from fractions import Fraction
from math import prod, isqrt
import sys

def saving(P, X):
    if P < 5 or X <= 0:
        raise ValueError("need primes 2,3,5 and positive cutoff")
    primes = [n for n in range(2, P+1) if all(n % d for d in range(2,isqrt(n)+1))]
    D = prod(Fraction(q-1,q) for q in primes)
    # Enumerate once by the exponent of each successive prime.
    S = [1]
    for q in primes:
        before = len(S)
        for i in range(before):
            m = S[i]*q
            while m <= X//3:
                S.append(m)
                m *= q
    unit = 10**14
    def cap(t, coprime):
        return D * Fraction(sum((unit+s-1)//s for s in S if s<=t and (not coprime or s%coprime)), unit)
    d3 = 1 - cap(X//3, None)
    d5 = Fraction(2,3) - cap(X//5, 3)
    return d3/9 + d5/25

if __name__=='__main__':
    print(saving(*map(int,sys.argv[1:])))
