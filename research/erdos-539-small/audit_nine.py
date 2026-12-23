"""Independent structural audit of the trace and the attaining witness.
This does not replace the Lean exhaustive transition check."""
import ast
import collections
from math import gcd
from pathlib import Path
import re
def require(condition, message):
    if not condition:
        raise RuntimeError(message)
witness={2,3,4,6,9,12,18,27,81}
cofactors={a//gcd(a,b) for a in witness for b in witness}
require(cofactors=={1,2,3,4,6,9,27,81}, "wrong witness")
nodes={}
normalize=lambda s: tuple(tuple(v) for v in ast.literal_eval(s))
for line in Path("nine-trace.txt").read_text().splitlines():
    match=re.fullmatch(r"(\d+) (\(\[[\d,]*\],\[[\d,]*\]\)) (\d+)(.*)",line)
    require(match is not None,"invalid trace line")
    d,s,count,kids=match.groups()
    key=(int(d),normalize(s))
    require(key not in nodes,"duplicate node")
    children=[normalize(v) for v in re.findall(r"\(\[[\d,]*\],\[[\d,]*\]\)",kids)]
    require(len(children)==int(count),"incorrect child count")
    nodes[key]=children
require(collections.Counter(d for d,_ in nodes)=={0:1,1:20,2:260,3:26},"unexpected depth counts")
require((0,((0,)*9,())) in nodes,"missing root")
for (d,state),children in nodes.items():
    for child in children:
        require((d+1,child) in nodes,"missing linked successor")
# Independently match every stored node, including the child lists, to the Lean literals.
lean_nodes={}
for p in Path(".").glob("NineCert[0-9]*.lean"):
    for line in p.read_text().splitlines():
        m=re.fullmatch(r"def node\d+ : Node := ⟨(\d+),(\(\[[\d,]*\],\[[\d,]*\]\)),(\[.*\])⟩",line)
        if m:
            d,s,kids=m.groups()
            key=(int(d),normalize(s))
            require(key not in lean_nodes,"duplicate Lean node")
            lean_nodes[key]=[tuple(tuple(v) for v in s) for s in ast.literal_eval(kids)]
require(lean_nodes==nodes,"Lean/trace mismatch")
print("Nine-point witness and 307 exact graph nodes independently matched.")
