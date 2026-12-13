"""Check the snapshot against the merged development, given both source directories."""
from pathlib import Path
import re
import sys

merged, snapshot = map(Path, sys.argv[1:])
original = merged / 'novel/476-prime-successor'
common = merged / 'novel/476-three-marks'
mods = re.search(r'^mods=\((.*)\)', (original / 'check.sh').read_text(), re.M)[1].split()
assert len(set(mods)) == 38
assert set(p.stem for p in snapshot.glob('*.lean')) == set(mods + ['Challenge', 'Solution'])
for module in mods:
    path = module + '.lean'
    folder = common if module in ('Transfer', 'Marks', 'Freeze') else original
    before = (folder / path).read_text()
    before = re.sub('^#print axioms .*\n', '', before, flags=re.M).rstrip()
    if module == 'Strategy':
        assert before.count('→ Board I → Prop') == 1
        before = before.replace('→ Board I → Prop', '→ (I → Equiv.Perm I) → Prop')
    after = (snapshot / path).read_text().rstrip()
    after = after.removeprefix('module\n\n').replace('public import ', 'import ')
    after = after.replace('@[expose] public section\n\n', '')
    if before != after:
        raise ValueError(f'Unexpected change in {module}')
print('All 38 proof modules agree with the merged sources after the documented conversion.')
