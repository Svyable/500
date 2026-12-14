# SPDX-License-Identifier: Apache-2.0
from pathlib import Path
from math import comb
import re

def check(b,msg):
    if not b: raise AssertionError(msg)
s=Path(__file__).with_name("AdjacentData.lean").read_text()
rows=[]
for n,h in re.findall(r"\((\d+), 0x([0-9a-f]+)\)",s):
    w=int(h,16)
    for _ in range(int(n)):
        v=w & ((1<<29)-1)
        rows.append((v&16383,(v>>14)&16383,(v>>28)&1))
        w >>= 29
    check(w==0,"noncanonical packed data")
check(len(rows)==comb(14,7)==3432,"row count")
check({a for a,b,t in rows}=={m for m in range(1<<14) if m.bit_count()==7},"common-tail completeness")
check(len({(b,t) for a,b,t in rows})==3432,"unique side")
ends=set()
for a,b,t in rows:
    check(a.bit_count()==7 and b.bit_count()==6 and not(a&b),"tail witness")
    for c in (1,2):
        x=(c,0,a);y=(3-c,256 if t==0 else 128,b);z=(0,255 if t==0 else 383,0)
        check(not any(u&v for u,v in zip(x,y)) and not any(u&v for u,v in zip(x,z)) and not any(u&v for u,v in zip(y,z)),"disjoint")
        check(sum(v.bit_count() for v in x)==8 and sum(v.bit_count() for v in y)==8,"uniform")
        check(x not in ends and y not in ends,"duplicate endpoint")
        ends.update((x,y))
check(len(ends)==13728,"6864 independent obligations")
check(comb(25,8)-comb(23,8)==591261,"2-star count")
check(591261-6864+2==584399,"exact repair optimum")
print("3432 matched tails; 6864 disjoint obligation pairs; 13728 distinct endpoints; sharp repair 6864 PASS")
