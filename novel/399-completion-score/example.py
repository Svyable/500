"""Brute force two cases without using graph compression or either counter."""
from itertools import product
from collections import Counter

x='00001112345678'
def valid(z):
    return sorted(Counter(z).values()) == [1]*7+[3,4]
for y,target in [('11120000436587',560),('22340056001782',32)]:
    if not (valid(x) and valid(y) and len(x)==len(y)==14 and all(a!=b for a,b in zip(x,y))):
        raise ValueError('bad input')
    found=sum(valid(z) for z in product(*zip(x,y)))
    if found!=target:raise ValueError('bad extension count')
    print(x,y,found,'completions out of 16384')
