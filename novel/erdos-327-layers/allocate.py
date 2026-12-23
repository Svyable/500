"""Assign each independent reduction to one batch along with its local joins."""
from pathlib import Path
from collections import Counter

def imports(mod):
    return [line.split()[1] for line in Path(mod+'.lean').read_text().splitlines()
            if line.startswith('import ')]

groups = [[] for _ in range(16)]
joins = [[] for _ in groups]
extra = []
for part in imports('SuffixRoot'):
    if part.startswith('Section'):
        j = int(part[7:]) % len(groups)
        joins[j].append(part)
        groups[j].extend(imports(part))
    else:
        extra.append(part)
for i, name in enumerate(sorted(extra)):
    groups[i%len(groups)].append(name)
for i, name in enumerate(sorted(p.stem for p in Path('.').glob('Head*Root.lean'))):
    j = i%len(groups)
    joins[j].append(name)
    groups[j].extend(imports(name))

expected = {p.stem for pat in ['*Part*.lean','*Carry*.lean'] for p in Path('.').glob(pat)}
assert Counter(x for group in groups for x in group) == Counter(expected)
for i,group in enumerate(groups):
    Path(f'leaves{i}').write_text(''.join(x+'\n' for x in sorted(group)))
    Path(f'joins{i}').write_text(''.join(x+'\n' for x in sorted(joins[i])))
    print(i,len(group),len(joins[i]))
