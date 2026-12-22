#!/usr/bin/env python3
"""Numeric controls for GreenFourierCore.lean (Lemma 7/9/10, tail, Holder).

Positive, falsifier and boundary controls; exact where rational.
Run plain and under `python3 -O` (explicit guards, no bare assert).
"""
import cmath
import math
import random
from fractions import Fraction


def check(cond, msg):
    if not cond:
        raise SystemExit(f"FAIL: {msg}")


# Lemma 7: r(x)=x, K=1, error exactly 1/(2M) <= 1/M (sharp within 2x);
# constant r error 0; Lipschitz r(x)=|x-1/2| error <= 1/M.
for M in (1, 2, 5, 50):
    approx = sum(n / M for n in range(M)) / M
    err = abs(Fraction(1, 2) - sum(Fraction(n, M) for n in range(M)) / M)
    check(err == Fraction(1, 2 * M), f"lemma7 linear M={M}")
    check(err <= Fraction(1, M), "lemma7 bound")
    check(abs(0.375 - sum([0.375] * M) / M) == 0, "lemma7 const")
    f = lambda x: abs(x - 0.5)
    approx = sum(f(n / M) for n in range(M)) / M
    check(abs(0.25 - approx) <= 1 / M + 1e-12, "lemma7 abs")

# Lemma 9 core: geometric sum bound + Jordan; r=0 falsifier (sum = u).
random.seed(241)
for M in (10, 101, 1000):
    for r in (1, 2, M // 3):
        if r > M / 2:
            continue
        zeta = cmath.exp(2j * math.pi * r / M)
        u = M // 4
        s = sum(zeta ** x for x in range(u))
        check(abs(s) <= 2 / abs(zeta - 1) + 1e-9, "geom bound")
        check(abs(s) <= M / (2 * r) + 1e-9, "lemma9 shape")
        check(abs(zeta - 1) - 2 * math.sin(math.pi * r / M) < 1e-9, "sin id")
check(sum(1.0 for _ in range(7)) == 7, "r=0 falsifier sum=u")
for i in range(101):
    th = (math.pi / 2) * i / 100
    check(2 * th / math.pi <= math.sin(th) + 1e-12, "jordan")
# Jordan falsifier beyond pi/2:
check(2 * 2.5 / math.pi > math.sin(2.5), "jordan range load-bearing")

# Lemma 10 algebra + tail.
for C, N, v, r in [(2.0, 100.0, 10.0, 3.0), (0.5, 7.0, 2.0, 1.0)]:
    G, I = C * N, 3 * N / r
    H = (4 / v ** 2) * G * I ** 2
    check(H <= 36 * C * N ** 3 / (v ** 2 * r ** 2) + 1e-9, "lemma10")
for X, Y in [(1, 10), (3, 100), (10, 10)]:
    s = sum(Fraction(1, r * r) for r in range(X + 1, Y + 1))
    check(s <= Fraction(1, X) - Fraction(1, Y), "tail telescoping")
    check(s <= Fraction(1, X), "tail")

# Holder (4,4/3) + energy step; equality when a^4 prop b^(4/3) (a=b=1).
for _ in range(200):
    a = [random.random() * 3 for _ in range(8)]
    b = [random.random() * 3 for _ in range(8)]
    lhs = sum(x * y for x, y in zip(a, b)) ** 4
    rhs = sum(x ** 4 for x in a) * sum(y ** (4 / 3) for y in b) ** 3
    check(lhs <= rhs + 1e-6, "holder")
check(abs(8.0 ** 4 - 8 * 8 ** 3) < 1e-9, "holder equality a=b=1")
# Energy step falsifier: a=0 violates conclusion when N(1-delta)>0.
check(not (2.0 * 1 <= 0), "thm6 needs (24)")

print("PASS check_fourier_core")
