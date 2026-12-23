#!/usr/bin/env python3
"""Independent packet and relabel audit; run with or without -O."""
import ast
from pathlib import Path
from itertools import combinations

source = Path(__file__).with_name("LocalStability.lean").read_text()
def rows(name):
    return ast.literal_eval(next(s.split(" := ",1)[1] for s in source.splitlines()
                                 if s.startswith(f"def {name} :")))
def wt(m): return m.bit_count() + (m & 7).bit_count()
def require(ok, msg):
    if not ok: raise RuntimeError(msg)
def check(B, rs, expected):
    require(len(rs) == expected, "packet count")
    flat = [m for r in rs for m in r]
    require(len(set(flat)) == 4*expected, "repeated deletion obligation")
    for r in rs:
        require(len(r) == 4 and all(0 < m < 65536 and wt(m) == 4 for m in r), "weight")
        require(all(not(a & b) for a,b in combinations([B,*r],2)), "disjointness")
        require(len(set([B,*r])) == 5, "distinctness")
A, B = rows("rowsA"), rows("rowsB")
check(56,A,47)
check(9,B,67)
total = 0
for b in range(65536):
    if wt(b) >= 4: continue
    heavy = sorted(range(3),key=lambda i: not(b>>i & 1))
    ordinary = sorted(range(3,16),key=lambda i: not(b>>i & 1))
    perm = heavy + ordinary
    def lift(m): return sum(1 << perm[i] for i in range(16) if m>>i & 1)
    rep, rs, count = (9,B,67) if b & 7 else (56,A,47)
    require(b & lift(rep) == b, "extension")
    check(b, [[lift(m) for m in r] for r in rs], count)
    total += 1
for b,h,count in [(56,0,47),(9,1,67)]:
    removed = [m for m in range(65536) if wt(m)==4 and not m&b and m>>h&1]
    require(len(removed)==count,"star count")
    for r in A if b==56 else B:
        require(sum(m in removed for m in r)==1,"each packet is hit once")
print(f"114 packets; 456 distinct packet obligations within their two separate certificates; {total} outside masks relabelled; both sharp star counts")

