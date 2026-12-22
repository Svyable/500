"""Turn untrusted search output into independently checkable implications."""
import re
import sys
from pathlib import Path

count = 192
lines = Path(sys.argv[1]).read_text().splitlines()
boards, trees = lines[::2], lines[1::2]
deps = [list(map(int, re.findall(r"@(\d+)@", s))) for s in trees]
assert sorted(j for ds in deps for j in ds) == list(range(len(trees)-1))
assert all(j < i for i, ds in enumerate(deps) for j in ds)
weights = [len(s) + 80*s.count('.node') for s in trees]
bins = [[] for _ in range(count)]
loads = [0]*count
for i in sorted(range(len(trees)), key=weights.__getitem__, reverse=True):
    k = min(range(count), key=loads.__getitem__)
    bins[k].append(i)
    loads[k] += weights[i]

def part(i):
    ds = deps[i]
    # Each implication assumes exactly the list of cut boards for this proof.
    req = ' ∧ '.join([f'(¬ Live 50 {boards[j]})' for j in ds]+['True'])
    def cut(m):
        j = int(m[1])
        return f".cut 50 {boards[j]} (fun h => h{'.2'*ds.index(j)}.1)"
    tree = re.sub(r"@(\d+)@", cut, trees[i])
    return f"""def b{i} : Board := {boards[i]}
noncomputable def t{i} : Tree ({req}) := {tree}
theorem step{i} : ({req}) → ¬ Live 50 b{i} := sound 50 64 b{i} t{i} (by decide +kernel)
"""

header = """namespace Blocks
set_option maxRecDepth 20000
set_option maxHeartbeats 100000000
"""
with open("Assembly.lean", "w") as glue:
    for k, ids in enumerate(bins):
        name = f"Shard{k:03}"
        print("import", name, file=glue)
        with open(name + ".lean", "w") as out:
            out.write("import Pair\n" + header)
            for i in ids:
                out.write(part(i))
            out.write("end Blocks\n")
    glue.write(header)
    for i, ds in enumerate(deps):
        arg = 'True.intro'
        for j in reversed(ds):
            arg = f'⟨dead{j},{arg}⟩'
        print(f'theorem dead{i} : ¬ Live 50 b{i} := step{i} {arg}', file=glue)
    print(f'theorem closed50 : ¬ Live 50 b{len(trees)-1} := dead{len(trees)-1}',file=glue)
    print('end Blocks',file=glue)
