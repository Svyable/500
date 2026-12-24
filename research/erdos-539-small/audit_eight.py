#!/usr/bin/env python3
"""Independent finite controls for the h(8) structural proof."""
from math import gcd
from itertools import combinations_with_replacement, product

def check(test, label):
    if not test:
        raise ValueError(label)

def main():
    profiles = {(r,b) for r in range(2,7) for b in range(1,6)
                if r+b<=7 and 8<=r*(6 if b==5 else b)
                and 16<=r*(b*(8-r-b)+1)}
    check(profiles == {(2,4),(3,3),(4,2),(4,3)}, 'profile list')
    A = {2,3,4,6,9,12,18,27}
    Q = {a//gcd(a,b) for a,b in product(A,repeat=2)}
    check(Q == {1,2,3,4,6,9,27}, 'attaining set')
    squares = {i*i for i in range(1,4)}
    check(not any(a+b==16 for a,b in product(squares,repeat=2)), 'square classes')
    # Independent two-coordinate projection check (not used in the Lean proof).
    corners = list(product(range(2),repeat=2))
    bags = list(combinations_with_replacement(corners,4))
    count = 0
    for low in bags:
        if len(set(low)) < 3:
            continue
        for up in bags:
            if any(sum(x[j] for x in low+up)!=4 for j in (0,1)):
                continue
            masks = {tuple(max(x[j]-y[j],0) for j in (0,1)) for x in up for y in low}
            check(len(masks)>=3,'balanced projected two-coordinate seam')
            count += 1
    print('PASS: exact witness, four profiles, square-class obstruction,',count,'balanced corner controls')
if __name__=='__main__':
    main()
