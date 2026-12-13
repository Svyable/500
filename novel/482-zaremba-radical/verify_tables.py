"""Recompute the residue witnesses in Offsets.lean and Seven.lean from scratch.

Lean verifies the inequalities independently. This script explains how to
find the integers and detects accidental changes to the serialized tables.
"""
from ast import literal_eval
from functools import cache
from math import gcd
from pathlib import Path

from replay_sharp import inputs

inputs = cache(inputs)
EMPTY = ((0, 0), [])


def good(q, r, s, k, w, z):
    e = abs(w*q - s*r*z)
    return (0 < z < q and w % s == k*z % s and e < q
            and 7*e*(q*z+e) <= s*q*q)


def coords(rev, n):
    q, a, r = inputs(n)
    return q, a if rev else r


def witness(rev, n, s, k):
    """Euclid on k/s - R/Q gives small errors with w congruent to k*z."""
    q, r = coords(rev, n)
    b, a = s*q, (k*q - s*r) % (s*q)
    i, j = 1, 0
    while a or abs(i) < s*q:
        z = abs(i)
        w = (s*r*z + (a if i > 0 else -a)) // q
        if good(q, r, s, k, w, z):
            return w, z
        if not a:
            break
        d, rem = divmod(b, a)
        b, a = a, rem
        i, j = j - i*d, i
    raise ArithmeticError((rev, n, s, k))


def entry(rev, s, k, seven):
    if s % 7 == 0 or gcd(s, k) != 1:
        return EMPTY
    # Index 14 suggests a default. Lean checks it on the entire interval
    # from index 9 on, or proves a moving certificate instead.
    default = witness(rev, 14, s, k)
    replacements = []
    for n in range(9):
        q, r = coords(rev, n)
        if (seven and n == 0 and s % 5 == 0) or good(q, r, s, k, *default):
            replacements.append(default)
        else:
            replacements.append(witness(rev, n, s, k))
    while replacements and replacements[-1] == default:
        replacements.pop()
    return default, replacements


def compare(source, header, expected):
    table = source.split(header, 1)[1].split("\n\n", 1)[0]
    if literal_eval(table.strip()) != expected:
        raise ValueError(header)


def main():
    root = Path(__file__).resolve().parent
    offsets = (root / 'Offsets.lean').read_text()
    seven = (root / 'Seven.lean').read_text()
    for rev, name in enumerate(('front', 'back')):
        for s in range(2, 38):
            if s % 7:
                row = [entry(rev, s, k, False) for k in range(s)]
                compare(offsets, f'private def {name}{s} := pick ', row)
        row = [(entry(rev, s, 7, True), entry(rev, s, s-7, True))
               for s in range(38, 218)]
        compare(seven, f'private def {name} : Bank := ', row)
    print('Reconstructed both witness tables from Euclidean division')


if __name__ == '__main__':
    main()
