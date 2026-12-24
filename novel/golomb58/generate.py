"""Reconstruct both standalone files from the pinned #361 inputs."""
import re
import subprocess
import sys
import tempfile
from pathlib import Path

here = Path(__file__).resolve().parent
src = here.parents[1] / 'research/golomb57'
ns = 'DisjointGolombRulersRefutation'
donor = Path(sys.argv[1]).resolve()
if subprocess.check_output(['git','rev-parse','HEAD'], cwd=donor, text=True).strip() != '81aca251f1565b8f14d278031ca46970a0d6de3b':
    raise SystemExit('wrong donor')
with tempfile.TemporaryDirectory() as tmp:
    work = Path(tmp)
    subprocess.run([sys.executable,src/'prepare.py',donor,work],check=True)
    subprocess.run([sys.executable,'generate_packets.py'],cwd=work,check=True)
    d = work/ns
    parts = [d/(n+'.lean') for n in 'Defs Core Sound10 Reflection Cert57 Witness57 Witness57Mirror Witness57Half PacketCompose'.split()]
    leaves = sorted((d/'CertifiedHalf').glob('*G*.lean'))
    if len(leaves) != 60:
        raise SystemExit('missing leaves')
    parts += leaves + [d/'CertifiedHalf'/(n+'.lean') for n in 'M0L52 M0L53 M0L54 M11L55 M11L56 M11L57 M11L60'.split()]
    parts.append(work/'Final57.lean')
    imports = []
    bodies = []
    for path in parts:
        lines = []
        for line in path.read_text().splitlines():
            if line in ('module','@[expose] public section'):
                continue
            if line.startswith(('import ','public import ')):
                mod = line.split()[-1]
                if mod.startswith('Mathlib.') and mod not in imports:
                    imports.append(mod)
                continue
            if line.startswith('#print axioms') and path != parts[-1]:
                continue
            lines.append(line)
        bodies.append('\n'.join(lines).strip())
    header = 'module\n' + ''.join('public import '+m+'\n' for m in imports)
    header += '\n/- Adapted and combined for Y(1,10) ≥ 58 from Hughes (81aca25) and Svyable/500 #361. Apache-2.0. -/\n@[expose] public section\n\n'
    solution = header + '\n\n'.join('section\n'+b+'\nend' for b in bodies)+'\n'
    defs = bodies[0].split('/-- The interval')[0]
    target = bodies[-1].split('theorem universal_golomb_ten_ge58')[1].split(':= by')[0]
    challenge = header + defs + 'theorem universal_golomb_ten_ge58'+target+':= by sorry\nend '+ns+'\n'
    if re.search(r'\b(sorry|admit|sorryAx|axiom|unsafe|native_decide)\b',solution):
        raise SystemExit('forbidden token')
    for name, data in [('Challenge.lean',challenge),('Solution.lean',solution)]:
        path = here/name
        if sys.argv[2:] == ['--write']:
            path.write_text(data)
        elif path.read_bytes() != data.encode():
            raise SystemExit('source drift: '+name)
