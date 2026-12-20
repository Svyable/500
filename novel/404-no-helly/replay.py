"""Integer replay of the construction and all deletion data."""
from math import gcd


def check():
    R, shifts, factors = 1, [], []
    for k in range(1, 10):
        m = 1 + 2310*R
        shifts = [385*R] + [z*m for z in shifts]
        R *= m
        factors = [m] + factors
        N = 385*R
        a, b, w = N//5, N//7, N//11
        if N % 6 != 1 or gcd(a, *shifts) != 77 or gcd(b, w) != 5*R:
            raise ValueError("generation")
        cases = [(11, 35*R, 1), (77, 5*R, 11)]
        cases += [(77*r, 5*(R//r), r) for r in factors]
        for omitted, (M, L, r) in enumerate(cases):
            if M*L != N or gcd(M, L) != 1 or M % r:
                raise ValueError("factorization")
            if omitted != 0 and (a % M or b % L or b % r or L % r == 0):
                raise ValueError("cross tile")
            if omitted != 1 and (w % L or w % r):
                raise ValueError("ternary shift")
            if any(s % M for i, s in enumerate(shifts, 2) if i != omitted):
                raise ValueError("binary shift")
        print(k+2, "tiles,", (6*N).bit_length(), "period bits, all deletions passed")


if __name__ == '__main__':
    check()
