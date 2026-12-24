#!/usr/bin/env python3
"""Controls for GreenSmoothing.lean (exact rational arithmetic).

Positive: plateau H(z)=1 for v/2 <= z <= N+v/2.
Falsifier: H(1+v/4) != 1 at N=20, v=40 (left edge), so the
plateau range is load-bearing and Green's v/N error is real.
Boundary: H(v/2)=1 and H(N+v/2)=1 exactly.
"""
from fractions import Fraction

def p(x):
    return Fraction(5, 2) - 40 * (x - Fraction(1, 2)) ** 4

def green_H(N, v):
    M = 2 * N + v
    L = N + v // 2
    G = [Fraction(1) if x < L else 1 - p(Fraction(x, L) - 1) for x in range(M)]
    I = [Fraction(1) if 1 <= x <= v // 4 else Fraction(0) for x in range(M)]
    def conv(f, g):
        return [sum(f[x] * g[(z - x) % M] for x in range(M)) for z in range(M)]
    return [Fraction(4, v) ** 2 * y for y in conv(G, conv(I, I))]

def main():
    for N, v in [(20, 8), (20, 40), (30, 12), (7, 4)]:
        H = green_H(N, v)
        for z in range(v // 2, N + v // 2 + 1):
            if H[z] != 1:
                raise SystemExit(f"plateau fails N={N} v={v} z={z}: {H[z]}")
        # shifted form
        for x in range(v // 4, N + v // 4 + 1):
            if H[x + v // 4] != 1:
                raise SystemExit(f"shifted plateau fails N={N} v={v} x={x}")
    H = green_H(20, 40)
    if H[1 + 10] == 1:
        raise SystemExit("falsifier failed: left-edge H unexpectedly 1")
    print(f"left-edge falsifier H(11) = {float(H[11]):.4f} != 1")
    print("check_smoothing: PASS")

if __name__ == "__main__":
    main()
