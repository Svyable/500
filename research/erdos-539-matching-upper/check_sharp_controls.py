#!/usr/bin/env python3
"""Independent scalar controls for the Erdős 539 C = 3/2 sharpening.

Positive: on a grid of L >= 262144, with dyadic t in (sqrt(L)/8,
sqrt(L)/4] and y = L/(4t) + L/(16 t^2) + 1/5, the exact scalar chain
used in Sharp.lean holds: size exponent >= L and positive-difference
excess <= (3/2) sqrt(L), using only log 2 <= 7/10 and the ceiling
slack exp(1/sqrt(L)).

Falsifier: the same chain with C = 7/5 fails at the left endpoint of
the dyadic window (39/80 + 1 = 1.4875 > 1.4), and dropping the
adaptive term L/(16 t^2) from y breaks the size exponent at the
boundary scale -- both ingredients are load-bearing for this chain
(the chain, not the theorem, is what is falsified).

Boundary: L = 262144 exactly (sqrt(L) = 512, t = 128), and the key
quadratic (8t - v)(39t - 10v) <= 0 at both window endpoints.
"""
import math


def check(cond, msg):
    if not cond:
        raise AssertionError(msg)


def depth(L):
    t = 1
    while 2 * t <= math.sqrt(L) / 4:
        t *= 2
    return t


def main():
    # Positive + boundary: exact chain from Sharp.lean.
    for L in [262144.0, 300000.0, 1e6, 1e7, 1e8, 1e10, 1e12]:
        v = math.sqrt(L)
        t = depth(L)
        check(v / 8 < t <= v / 4, f"depth window L={L}")
        check(t > 64, f"t > 64 L={L}")
        y = L / (4 * t) + L / (16 * t * t) + 0.2
        check(y >= v, f"y >= v L={L}")
        # size: -(7/10) t + (4t - 1) y >= L  (log 2 <= 7/10)
        check(-0.7 * t + (4 * t - 1) * y >= L, f"size L={L}")
        # defect bound used in Lean
        check(L / (16 * t * t) <= 4, f"defect L={L}")
        # q excess: 7t/2 + 2t(y + 1/v) <= L/2 + (3/2) v
        check(3.5 * t + 2 * t * (y + 1 / v) <= L / 2 + 1.5 * v,
              f"q excess L={L}")
        # key quadratic on the window
        check(39 * t / 10 + L / (8 * t) <= 119 * v / 80, f"key L={L}")
    # Boundary exact values.
    check(depth(262144.0) == 128, "boundary t = 128")
    v = 512.0
    for t in (v / 8, v / 4):
        check((8 * t - v) * (39 * t - 10 * v) <= 0, "endpoint quadratic")
    # Falsifier 1: C = 7/5 fails for this chain at u = t/v = 1/8:
    # excess coefficient 39/(10*8) + 1 = 1.4875 > 1.4.
    check(39 / 80 + 1 > 7 / 5, "C=7/5 falsifier")
    # Falsifier 2: without the adaptive term L/(16 t^2), size fails
    # at the left-endpoint scale L = 262144, t = 64.
    L, t = 262144.0, 64
    y_bad = L / (4 * t) + 0.2
    check(-0.7 * t + (4 * t - 1) * y_bad < L, "adaptive term falsifier")
    # Falsifier 3: crude depth t ~ sqrt(L) (the C = 9 choice) breaks
    # the 3/2 excess: coefficient 39/10 + 1/8 > 3/2.
    check(39 / 10 + 1 / 8 > 3 / 2, "crude depth falsifier")
    print("sharp controls OK")


if __name__ == "__main__":
    main()
