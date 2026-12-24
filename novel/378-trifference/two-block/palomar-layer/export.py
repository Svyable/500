"""Build a stand-alone, module-only Palomar tree for the adjacent-layer maximum."""
from pathlib import Path
import sys, re, shutil
base = Path(__file__).resolve().parent
src = base.parent
out = Path(sys.argv[1]).resolve()
out.mkdir(exist_ok=True,parents=True)
names = 'TwoBlock Density Ternary Four Rectangular Tilt LayerBook Rebate'.split()
for n in names:
    text = (src / (n+'.lean')).read_text()
    text = re.sub(r'^import ', 'public import ',text,flags=re.M)
    last = text.rindex('public import ')
    cut = text.index('\n',last)
    text = 'module\n'+text[:cut]+'\n\n@[expose] public section\n'+text[cut:]
    if n=='Rectangular':
        text+='\nend Trifference.ThreeBlock\n'
    (out/(n+'.lean')).write_text(text)
for f in ('comparator.json','lakefile.toml','lake-manifest.json','lean-toolchain','formalization.yaml','verify.sh','README.md'):
    if (base/f).exists():
        shutil.copyfile(base/f,out/f)
shutil.copyfile(src.parents[2]/'LICENSE',out/'LICENSE')
(out/'Solution.lean').write_text('module\npublic import Rebate\n')
(out/'Challenge.lean').write_text((base/'Challenge.lean.in').read_text().replace('@PROOF@','sorry'))
(out/'.github/workflows').mkdir(parents=True,exist_ok=True)
shutil.copyfile(base/'package.yml',out/'.github/workflows/atlas378-layer.yml')
