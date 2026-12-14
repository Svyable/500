"""Exhaust both signed affine forms independently on one small example."""
from math import gcd
from replay_residue import digits, maximum


def check():
    q, t, k, A, C = 21114, 2, 2, 26093, 2
    assert gcd(A, t*q) == 1 and max(digits(t*q, A)) == k
    forms = {(a*A+b) % q for a in range(-C, C+1) for b in range(-C, C+1)}
    units = {z for z in forms if gcd(z, q) == 1}
    outputs = {x*pow(y, -1, q) % q for x in units for y in units}
    peaks = {x: max(digits(q, x)) for x in sorted(outputs)}
    assert peaks == {1: 21114, 3613: 6, 4979: 6, 16135: 6, 17501: 6, 21113: 21113}
    assert min(peaks.values()) == maximum(k, t)
    assert gcd(q, 5677) == 1 and max(digits(q, 5677)) == 3
    print('Height two', peaks, 'outside the menu 5677 gives 3')


if __name__ == '__main__':
    check()
