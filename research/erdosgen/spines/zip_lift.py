#!/usr/bin/env python3
"""Exact finite checks of the parity zip; not a Lean cardinality proof."""
from itertools import combinations
from collections import defaultdict
from math import comb

def levels(q):
    r=(q+1)//2; s=(q+2)//2
    A=list(map(frozenset,combinations(range(q),r-1)))
    B=list(map(frozenset,combinations(range(q),s-1)))
    U=frozenset(range(q))
    words=[]
    for i,X in enumerate(A):
        for j,Y in enumerate(B):
            if X.isdisjoint(Y):
                z,=U-X-Y
                words.append((i,j,z))
    return A,B,words

def projections(words):
    xy=defaultdict(set); xz=defaultdict(set); yz=defaultdict(set)
    for x,y,z in words:
        xy[x,y].add(z); xz[x,z].add(y); yz[y,z].add(x)
    return xy,xz,yz

def check_linear_closed(words):
    xy,xz,yz=projections(words)
    if not all(len(v)==1 for p in (xy,xz,yz) for v in p.values()):
        raise ValueError("not linear")
    px=defaultdict(set); py=defaultdict(set)
    for x,y,z in words:
        px[x].add(z); py[y].add(z)
    for x,y in xy:
        if px[x]&py[y] != xy[x,y]:
            raise ValueError("spurious triangle")
    return px,py

for q in (4,6,8,10):
    A,B,C=levels(q)
    rows=len(A)+len(B); cols=rows
    # First component rows A, columns B. Second component transpose
    # rows B and columns A with offset to make components disjoint.
    old=C+[(len(A)+y,len(B)+x,z) for x,y,z in C]
    px,py=check_linear_closed(old)
    safe=[(x,y) for x in range(rows) for y in range(cols) if not (px[x]&py[y])]
    added=[(x,y,q) for x,y in safe]
    if len(safe)!=len(B) or len(set(x for x,y in safe))!=len(safe) or len(set(y for x,y in safe))!=len(safe):
        raise ValueError("not exact matching")
    full=old+added
    check_linear_closed(full)
    s=q//2
    if len(full)!=(s+1)*comb(q+1,s):
        raise ValueError("wrong cardinal")
    print(q,"→",q+1, "alphabet",rows,"×",cols, "old",len(old),"new",len(added),"total",len(full))

for q in (3,5,7,9):
    A,B,C=levels(q); px,py=check_linear_closed(C)
    if any(not (px[x]&py[y]) for x in px for y in py):
        raise ValueError("odd palette safe cell")
    print(q,"odd core no fresh-color cell")

# Negative controls isolate the two failure mechanisms.
for bad in (
    [(0,0,1),(0,1,0),(1,0,0)],
    [(0,0,1),(0,1,0),(1,0,0),(0,0,2)],
):
    try:
        check_linear_closed(bad)
    except ValueError:
        pass
    else:
        raise RuntimeError("invalid control accepted")
print("negative controls rejected")
