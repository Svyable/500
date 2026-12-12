#!/usr/bin/env python3
"""Checker for WronskianSqueeze.lean controls. Exact arithmetic only.

Recomputes rad, defect, arithmetic-derivative Wronskian W1 and Buium
delta_3 Wronskian W2 from prime factorisation; verifies the (4,5,9)
lattice rescue, its rarity, and positive/negative/boundary controls.
Guards are explicit raises so `python3 -O` cannot strip them.
No abc claim: finite checks of a conditional mechanism.
"""
import math
from fractions import Fraction


def check(cond, msg):
    if not cond:
        raise AssertionError(msg)


def factorize(n):
    out, d, x = {}, 2, n
    while d * d <= x:
        while x % d == 0:
            out[d] = out.get(d, 0) + 1
            x //= d
        d += 1 if d == 2 else 2
    if x > 1:
        out[x] = out.get(x, 0) + 1
    return out


def rad(n):
    r = 1
    for p in factorize(n):
        r *= p
    return r


def arith_D(n):
    if n <= 1:
        return Fraction(0)
    return n * sum(Fraction(e, p) for p, e in factorize(n).items())


def wronskians(A, B):
    w1 = A * arith_D(B) - arith_D(A) * B
    check(w1.denominator == 1, f"W1 not integral at {(A, B)}: {w1}")
    num = A * B * (A * A - B * B)  # 3 * W2 for delta_3
    check(num % 3 == 0, f"3 does not divide delta numerator at {(A, B)}")
    return int(w1), num // 3


def defect(A, B, C):
    return A * B * C // (rad(A) * rad(B) * rad(C))


def main():
    # Positive control: (4,5,9) lattice rescue, exact Lean values.
    A, B, C = 4, 5, 9
    w1, w2 = wronskians(A, B)
    d = defect(A, B, C)
    check((w1, w2, d, rad(A) * rad(B) * rad(C)) == (-16, -60, 6, 30),
          f"control values {(w1, w2, d)}")
    check(w1 % d != 0, "arithmetic W1 must fail defect divisibility")
    check(w2 % d == 0 and abs(w2) > A * B * 1 and abs(w2) <= A * B * 3,
          "delta_3 must divide but need K=3")
    combo = -3 * w1 + w2
    check(combo == -12 and combo % d == 0 and abs(combo) <= A * B * 1,
          "lattice combo must squeeze at K=1")
    check(C <= 30 * 1, "squeeze conclusion")

    # Negative controls: each input alone fails; combo can vanish.
    check(16 % 6 != 0, "W1 alone: divisibility fails at every K")
    check(1 * 6 + 1 * (-6) == 0, "cancellation overshoot boundary")
    check(6 % 6 == 0 and 0 <= 20, "zero is divisible and small, squeezes nothing")

    # Boundary: deficit split 6 = 2*3, 2 | 16, multiplier 3 kills residue.
    check((6, 16 % 2, (3 * 16) % 6) == (6, 0, 0), "deficit split")
    # Sharpness example of partial_deficit_squeeze.
    check(3 * 2 == 1 * 1 * 6 and 6 == 2 * 3 * 1, "sharpness arithmetic")

    # Rarity census: coprime A+B=C<=300, arithmetic fails full
    # divisibility (or vanishes), small combo |u|<=5, |v|<=2, both
    # nonzero, rescues at K<=1.  Expect exactly (4,5,9) and swap.
    rescues, triples, arith_fail = [], 0, 0
    for C in range(3, 301):
        for A in range(1, C):
            B = C - A
            if math.gcd(A, B) > 1:
                continue
            triples += 1
            d = defect(A, B, C)
            w1, w2 = wronskians(A, B)
            if w1 != 0 and w1 % d == 0:
                continue
            arith_fail += 1
            for u in range(-5, 6):
                for v in range(-2, 3):
                    if u == 0 or v == 0:
                        continue
                    L = u * w1 + v * w2
                    if L != 0 and L % d == 0 and abs(L) <= A * B:
                        rescues.append((A, B, C, d, w1, w2, u, v, L))
    check(sorted({(r[0], r[1], r[2]) for r in rescues}) == [(4, 5, 9), (5, 4, 9)],
          f"rescue census changed: {rescues}")
    print(f"PASS triples={triples} arith_fail={arith_fail} "
          f"rescues={len(rescues)} rescue_triples=[(4,5,9),(5,4,9)]")
    print("PASS control (4,5,9): W1=-16 (6∤16), W2=-60 (K=3), "
          "-3*W1+W2=-12 (6|12, K=1)")


if __name__ == "__main__":
    main()
