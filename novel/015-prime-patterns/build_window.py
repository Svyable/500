"""Regenerate the data used in Window.lean from the #855 sieve."""
from pathlib import Path
from math import isqrt

# Erdős Problem a Day, report 855, equation (4), 27 July 2026.
# https://www.erdosproblemaday.com/report/855
SIEVE = [(2,0),(3,2),(5,0),(7,4),(11,6),(13,11),(17,2),(19,10),
         (23,12),(29,5),(31,16),(37,35),(41,5),(43,22),(47,24),
         (53,45),(59,30),(61,27),(67,34),(71,36),(73,40),
         (89,52),(97,5),(101,26),(113,14)]

def prime(n):
    return n >= 2 and all(n % d for d in range(2, isqrt(n)+1))

def missing(H, p):
    occupied = {h % p for h in H}
    return next(i for i in range(p) if i not in occupied)

def offsets():
    return [h for h in range(1, 3160) if all(h % p != a for p, a in SIEVE)]

def data():
    H = offsets()
    residues = [missing(H, p) if prime(p) else 0 for p in range(len(H)+1)]
    def vector(name, xs):
        rows = [', '.join(map(str, xs[i:i+16])) for i in range(0, len(xs), 16)]
        return 'def ' + name + ' : List ℕ := [\n  ' + ',\n  '.join(rows) + ']\n'
    return vector('offsets', H) + '\n' + vector('omissions', residues)

if __name__ == '__main__':
    print(data(), end='')
