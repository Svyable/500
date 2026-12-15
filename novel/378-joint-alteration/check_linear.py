"""Exact check of an exploratory 4+4+3 linear table, Atlas 378.
Each digit vector represents an element of F_3^5, least significant first.
The score counts differences from the first word by translation invariance.
"""
from itertools import product

columns = [10, 120, 202, 192, 226, 22, 13, 3, 16, 115, 151]

def digits(a):
    return [(a // 3**i) % 3 for i in range(5)]

def word(x):
    return tuple(sum(u*v for u, v in zip(digits(x), digits(a))) % 3 for a in columns)

words = list(map(word, range(243)))
assert len(set(words)) == 243
hist = [0]*8
for x, y in product(words, repeat=2):
    mask = 0
    for i, (a, b) in enumerate(zip(x, y)):
        if a*b == 2:
            mask |= 1 << (i//4)
    hist[mask] += 1
assert hist[0] == 2575
assert all(hist[1 << j] > 0 for j in range(3))
assert 2575 * 1162579**22 > 243**2 * 1000000**22
print(hist, (243**2/hist[0])**(1/22))
