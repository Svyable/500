#!/usr/bin/env python3
"""Exact text-size / roundtrip audit for single-Nat row packing.

Reads the generated 3,000-row tuple chunk from Verifier.lean,
encodes each row mixed-radix kind + 3*(e1 + E*(e2 + E*(e3 + E*w))),
E = 25^8, and measures literal digit counts tuple vs single-Nat.
Falsifiers: kind>=3 collision, edge>=E collision, mutated weight.
Explicit guards; run plain and under python3 -O.
"""
import re, os, sys
HERE=os.path.dirname(os.path.abspath(__file__))
E=25**8
def check(c,m):
    if not c: raise SystemExit("REJECT: "+m)
s=open(os.path.join(HERE,"Verifier.lean")).read()
chunk=s.split("BEGIN GENERATED CHUNK")[1].split("END GENERATED CHUNK")[0]
rows=[tuple(map(int,m)) for m in re.findall(r"\((\d+),(\d+),(\d+),(\d+),(\d+)\)",chunk)]
check(len(rows)==3000,"chunk size")
def enc(r):
    k,a,b,c,w=r; return k+3*(a+E*(b+E*(c+E*w)))
def dec(n):
    return (n%3,n//3%E,n//3//E%E,n//3//E//E%E,n//3//E//E//E)
for r in rows:
    check(r[0]<3 and all(x<E for x in r[1:4]),"row bounds")
    check(dec(enc(r))==r,"roundtrip")
tuple_digits=sum(len(str(x)) for r in rows for x in r)
single_digits=sum(len(str(enc(r))) for r in rows)
tuple_text=sum(len(str(r).replace(" ","")) for r in rows)
single_text=sum(len(str(enc(r)))+1 for r in rows)
print(f"rows=3000 tuple_digits={tuple_digits} single_digits={single_digits} "
      f"tuple_text={tuple_text} single_text={single_text} "
      f"max_single_digits={max(len(str(enc(r))) for r in rows)}")
check(enc((3,0,0,0,1))==enc((0,1,0,0,1)),"kind wrap falsifier")
check(enc((0,E,0,0,1))==enc((0,0,1,0,1)),"edge wrap falsifier")
check(dec(enc((2,E-1,E-1,E-1,282182)))==(2,E-1,E-1,E-1,282182),"boundary")
# Verdict arithmetic: single-Nat literal text must beat tuple to be a parse cut.
print("VERDICT single-Nat literal is LARGER" if single_text>tuple_text
      else "VERDICT single-Nat literal is smaller")
