"""Recompute the large admissible tuple and its costs independently of Lean."""
import ast
import re
import sys
from math import isqrt
from pathlib import Path

W = 515619
H = 43725
CAP = 42707


def require(ok, name):
    if not ok:
        raise ValueError(name)


def primes_to(n):
    marked = bytearray(n+1)
    for p in range(2, isqrt(n)+1):
        if marked[p] == 0:
            marked[p*p::p] = b'\1'*((n-p*p)//p+1)
    return [p for p in range(2, n+1) if not marked[p]]


def cells(text, name):
    return ast.literal_eval(re.search(r'def '+name+r' : List .*? :=\s*(\[.*?\])', text, re.S)[1])


def check_code(row, word, n):
    p, code = row
    k, r = divmod(code, p)
    require(k > 0 and p*(1 << k) >= 1 << n, 'short progression')
    require(all(word[i] == '0' for i in range(r, len(word), p)), 'occupied class')


def check():
    source = Path('Summit.lean').read_text()
    word = int(re.search(r'def pattern : ℕ := (0x[0-9a-f]+)', source)[1], 16)
    binary = bin(word)[2:][::-1]
    offsets = [i for i, b in enumerate(binary) if b == '1']
    require(len(offsets) == H and offsets[0] == 1 and offsets[-1] == W, 'offset pins')
    primes = primes_to(W)
    require(len(primes) == CAP and H-CAP == 1018, 'prime count')
    require(43*(H-CAP-1) == H+6 and 447*(H-CAP) > 10*H, 'rates')
    for label, n in [('small', H), ('sieve', W)]:
        rows = cells(source, label)
        require([p for p, k in rows] == [p for p in primes if p*p <= n], 'sieve factors')
        require(all(p*(1 << k) >= n for p, k in rows), 'sieve coverage')
    mods = []
    for name in re.findall(r'def (codes\d+) :', source):
        rows = cells(source, name)
        mask, shift = re.search(r'def mask'+name[5:]+r' : ℕ := (0x[0-9a-f]+) <<< (\d+)', source).groups()
        require(int(mask, 16) << int(shift) == sum(1 << p for p, _ in rows), 'chunk bitmap')
        for row in rows:
            check_code(row, binary, 19)
            mods.append(row[0])
    require(mods == [p for p in primes if p <= H], 'prime coverage')
    for wrong in [(2, 39), (2, 2)]:
        try:
            check_code(wrong, binary, 19)
        except ValueError:
            continue
        raise ValueError('mutated omission accepted')
    if len(sys.argv) == 2:
        Path(sys.argv[1]).write_text(" ".join(map(str, offsets)))
    print('Checked', len(mods), 'prime omissions,', H, 'offsets,', CAP, 'primes and 1018 surplus')


if __name__ == '__main__':
    check()
