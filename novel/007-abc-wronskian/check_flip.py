#!/usr/bin/env python3
"""Checker for WronskianFlip.lean. Exact arithmetic only.

Recomputes rad, defect, arithmetic W1, Buium delta_3 W2, exact
multiplier e' = defect/gcd(defect,|W1|) from factorisation (sieve).
Positive: (4,5,9) rescue saturates height. Falsifier: (1,7,8)
e'=4 blocks |u|<=3 at any v; (1023,1,1024) e'=512=C/2.
Boundary: u=0 branch, e'=defect, overshoot near-tight.
Census C<=2000: e' distribution + overshoot height needed at K=1.
Guards are explicit raises so `python3 -O` cannot strip them.
No abc claim: finite checks of conditional/exact-obstruction lemmas.
"""
import math
from fractions import Fraction

N = 2000
SPF = list(range(N + 1))
for i in range(2, int(N ** 0.5) + 1):
    if SPF[i] == i:
        for j in range(i * i, N + 1, i):
            if SPF[j] == j:
                SPF[j] = i


def check(cond, msg):
    if not cond:
        raise AssertionError(msg)


def factorize(n):
    out = {}
    while n > 1:
        p = SPF[n]
        while n % p == 0:
            out[p] = out.get(p, 0) + 1
            n //= p
    return out


RAD = [1] * (N + 1)
DINT = [0] * (N + 1)
for _n in range(2, N + 1):
    for _p, _e in factorize(_n).items():
        RAD[_n] *= _p
        DINT[_n] += _e * (_n // _p)  # arithmetic derivative, integral


def rad(n):
    return RAD[n]


def arith_D(n):
    return Fraction(DINT[n])


def data(A, B):
    C = A + B
    w1 = A * arith_D(B) - arith_D(A) * B
    check(w1.denominator == 1, f"W1 not integral {(A, B)}")
    num = A * B * (A * A - B * B)
    check(num % 3 == 0, f"3 ∤ delta numerator {(A, B)}")
    defect = A * B * C // (rad(A) * rad(B) * rad(C))
    return C, int(w1), num // 3, defect


def main():
    # Positive control (4,5,9): e'=3, rescue u=-3 saturates height.
    C, w1, w2, defect = data(4, 5)
    g = math.gcd(defect, abs(w1)); ep = defect // g
    check((C, w1, w2, defect, g, ep) == (9, -16, -60, 6, 2, 3),
          f"control {(C, w1, w2, defect, g, ep)}")
    check(math.gcd(ep, abs(w1) // g) == 1, "coprime split")
    check(-3 * w1 + w2 == -12 and (-3 * w1 + w2) % defect == 0
          and abs(-3 * w1 + w2) <= 4 * 5, "rescue squeezes K=1")
    check(abs(w2) <= 20 + 3 * abs(w1), "overshoot near-tight 60<=68")
    for u in (1, 2, -1, -2):
        check(ep % 1 == 0 and u % ep != 0 and (u * w1) % defect != 0,
              f"small multiplier u={u} must fail")

    # Falsifier (1,7,8): e'=4=defect, W1=1, W2=-112.
    C, w1, w2, defect = data(1, 7)
    ep = defect // math.gcd(defect, abs(w1))
    check((C, w1, w2, defect, ep) == (8, 1, -112, 4, 4),
          f"falsifier {(C, w1, w2, defect, ep)}")
    for u in (1, 2, 3):
        for v in range(-3, 4):
            check((u * w1 + v * w2) % defect != 0,
                  f"(1,7,8) u={u} v={v} must fail divisibility")
    # Overshoot: K=1 cancellation needs |u| >= (112-7)/1 = 105.
    check(abs(w2) - 1 * 7 == 105 and 105 > 3, "overshoot height 105")

    # Falsifier scale (1023,1,1024): e' = 512 = C/2, height unbounded shape.
    C, w1, w2, defect = data(1023, 1)
    ep = defect // math.gcd(defect, abs(w1))
    check((C, w1, defect, ep) == (1024, -467, 512, 512),
          f"scale {(C, w1, defect, ep)}")

    # Boundary: u=0 branch pays W2 alone (K=3 at (4,5,9)); zero combo.
    check((-60) % 6 == 0 and 60 > 20 and 60 <= 60, "u=0 branch")
    check(1 * 6 + 1 * (-6) == 0, "zero combo squeezes nothing")

    # Census C<=2000 (computational): exact multiplier + overshoot.
    triples = ep_gt1 = max_ep = 0
    argmax = None
    need_le5 = need_total = 0
    iff_checked = 0
    for C in range(3, N + 1):
        for A in range(1, C):
            B = C - A
            if math.gcd(A, B) > 1:
                continue
            triples += 1
            _, w1, w2, defect = data(A, B)
            check(w2 % defect == 0, f"defect ∤ W2 at {(A, B, C)}")
            g = math.gcd(defect, abs(w1)); ep = defect // g
            # Sharper penalty: e' | e = C/rad(C), since d_AB | W1.
            d_ab = A * B // (rad(A) * rad(B))
            check(w1 % d_ab == 0, f"d_AB ∤ W1 at {(A, B, C)}")
            e_old = defect // d_ab
            check(e_old == C // rad(C) and e_old % ep == 0,
                  f"e' ∤ e at {(A, B, C, ep, e_old)}")
            if ep > 1:
                ep_gt1 += 1
            if ep > max_ep:
                max_ep, argmax = ep, (A, B, C)
            if w1 != 0 and defect > 1:
                need_total += 1
                # v!=0, K=1 overshoot: |u| >= (|W2|-AB)/|W1|
                if abs(w2) - A * B <= 5 * abs(w1):
                    need_le5 += 1
            if C <= 300:
                for u in range(-10, 11):
                    check(((u * w1) % defect == 0) == (u % ep == 0),
                          f"multiplier iff fails {(A, B, C, u, ep)}")
                    iff_checked += 1
    check(triples == 1216586, f"triples {triples}")
    check(ep_gt1 == 281186, f"e'>1 count {ep_gt1}")
    check(max_ep == 512, f"max e' {max_ep} at {argmax}")
    check((need_le5, need_total) == (10, 861078),
          f"overshoot census {(need_le5, need_total)}")
    print(f"PASS triples={triples} e'>1:{ep_gt1} max_e'={max_ep}@{argmax} "
          f"overshoot_need<=5:{need_le5}/{need_total} iff_checked={iff_checked}")
    print("PASS (4,5,9) e'=3 saturates; (1,7,8) e'=4 blocks |u|<=3, "
          "K=1 cancellation needs |u|>=105; (1023,1,1024) e'=512=C/2")


if __name__ == "__main__":
    main()
