#!/usr/bin/env python3
"""Independent literal replay of the published words and every supplied pack.
No assertions: checks are also active under python -O."""
from pathlib import Path
import ast
import re

ROOT = Path(__file__).resolve().parent
N = 539

def require(ok, msg):
    if not ok:
        raise ValueError(msg)

def support(t, fixed):
    x, y = t
    return {x, y, x+y} - {fixed}

def validate_pack(a, fixed, c, triples, used):
    for x, y in triples:
        require(0 < x and 0 < y and x+y <= N, ("triple", x, y))
        require(fixed in {x,y,x+y}, ("fixed", fixed, x,y))
        s = support((x,y), fixed)
        require(s and all(0 < i < N and a[i] == c for i in s),
                ("wrong support", c, x,y,s))
        require(used.isdisjoint(s), ("overlap", s))
        used.update(s)

def run():
    lean = (ROOT / "Repair.lean").read_text()
    for letter, goal in (("A",39),("B",41)):
        word = (ROOT / ("word"+letter+".txt")).read_text().strip()
        require(len(word) == 538 and set(word) <= set("123456"), "alphabet")
        a = [0]+list(map(int,word))
        literal = re.search(r"def old"+letter+r" .*?#\[([0-9, ]+)\]", lean)
        require(literal is not None, "missing Lean word")
        require(list(map(int,literal.group(1).split(","))) == a, "word drift")
        checks = 0
        for x in range(1,N):
            for y in range(x,N-x):
                checks += 1
                require(not(a[x]==a[y]==a[x+y]), ("bad donor",x,y))
        require(checks==72361, "pair count")
        bases = {int(c):ast.literal_eval(body) for c,body in re.findall(
            r"^def base"+letter+r"([1-6]) : List \(Nat × Nat\) := (\[.*\])$",lean,re.M)}
        extra = {(int(c),int(x),int(d)):ast.literal_eval(body)
                 for c,x,d,body in re.findall(
            r"^def extra"+letter+r"([1-6])_(\d+)_([1-6]) : List \(Nat × Nat\) := (\[.*\])$",lean,re.M)}
        require(set(bases)==set(range(1,7)), "base coverage")
        seen = set()
        lower = []
        for c,base in sorted(bases.items()):
            require(base==[(x,N-x) for x in range(1,270) if a[x]==a[N-x]==c],
                    ("base drift",c))
            used=set()
            validate_pack(a,N,c,base,used)
            if len(base)>=goal:
                lower.append(len(base))
                continue
            xs={x for cc,x,d in extra if cc==c}
            require(len(xs)==2 and tuple(sorted(xs)) in base, ("anchor",c,xs))
            totals=[]
            for x in xs:
                for d in range(1,7):
                    if d==c: continue
                    key=(c,x,d)
                    require(key in extra, ("case missing",key))
                    pack=extra[key]
                    validate_pack(a,x,d,pack,set(used))
                    totals.append(len(base)+len(pack))
                    seen.add(key)
            lower.append(min(totals))
        require(seen==set(extra),"unused or unexpected packs")
        require(min(lower)>=goal,("radius",lower))
        print(f"{letter}: {checks} donor pairs; base counts {[len(bases[c]) for c in range(1,7)]}; "
              f"{len(extra)} checked conditional packs; lower bounds {lower}; min {min(lower)}")
    print("All literal certificates passed.")

if __name__ == "__main__":
    run()
