#!/usr/bin/env python3
"""Exact scaled-integer controls for the entropy-flag surplus interface.

Positive: stagewise-paid flag has surplus >= 0.
Falsifier: one unpaid stage, no repayment -> surplus < 0.
Boundary: exact payment -> surplus 0; zero-length stage is free.
Telescope: gains bounded by potential drops sum to <= f0 - fn,
and a gain exceeding its drop breaks the bound (falsifier).
"""
from fractions import Fraction


def surplus(lengths, entropies, costs):
    return sum(l * (e - c) for l, e, c in zip(lengths, entropies, costs))


def main():
    # Positive, exact rationals (Yoon stage lengths are real; scale D).
    lengths = [Fraction(1, 2), Fraction(1, 3), Fraction(1, 6)]
    entropies = [Fraction(3), Fraction(2), Fraction(5)]
    costs = [Fraction(2), Fraction(2), Fraction(4)]
    s = surplus(lengths, entropies, costs)
    assert s == Fraction(1, 2) + 0 + Fraction(1, 6), s
    assert s >= 0
    # Scaled-integer form D=6 matches Lean interface.
    assert surplus([3, 2, 1], [3, 2, 5], [2, 2, 4]) == 4

    # Falsifier: unpaid stage, later exact stages cannot hide it.
    assert surplus([1, 1], [1, 2], [3, 2]) == -2
    # Boundary: exact payment and zero-length unpaid stage.
    assert surplus([5], [7], [7]) == 0
    assert surplus([0, 1], [0, 2], [99, 2]) == 0

    # Quotient-chain telescope.
    f = [10, 7, 7, 2, 0]
    gains = [3, 0, 5, 2]
    assert all(g <= f[i] - f[i + 1] for i, g in enumerate(gains))
    assert sum(gains) <= f[0] - f[-1]
    # Falsifier: gain exceeding drop breaks total bound.
    bad = [4, 0, 5, 2]
    assert sum(bad) > f[0] - f[-1]

    # Exponent enclosure arithmetic from donor statement (audit only).
    lo = Fraction(355538522968107721958409, 10**24)
    hi = Fraction(359429856288303485668645, 10**24)
    assert Fraction(355538522968, 10**12) < lo < hi < Fraction(359429856289, 10**12)
    assert lo > Fraction(27, 76) > Fraction(354, 1000)

    print("PASS entropy-flag surplus/telescope controls")


if __name__ == "__main__":
    main()
