"""Build two isolated Palomar modules from the audited declarations."""
from pathlib import Path
import re,sys,json
root=Path(__file__).parent
dst=Path(sys.argv[1])
dst.mkdir(parents=True,exist_ok=True)
header="""module
public import Init
@[expose] public section
namespace TopTwo
set_option maxRecDepth 10000
set_option maxHeartbeats 10000000
"""
names=['eight_upper','nine_obstruction','ceiling','triangle_pentagon','identity','transfer']
defs=['Ballot','Profile','Committee','valid','hit','forced','score','triples','eight','nine','five','repeatVotes','mix','Good','credit','back','schedule','mass','value','deficit','outsiders']
challenge,solution=header,header
for m in ['Bounds','Scaling','Family','Transfer']:
    src=(root/(m+'.lean')).read_text().split('namespace TopTwo')[1].split('end TopTwo')[0]
    src=re.sub(r'^#print.*$','',src,flags=re.M)
    solution+=src
    for t in re.split(r'\n\s*\n',src.strip()):
        t=t.strip()
        if re.search(r'^(?:abbrev|def) ',t,re.M):
            challenge+='\n'+t+'\n'
        elif any('theorem '+n+' ' in t for n in names):
            challenge+='\n'+t.split(':=')[0]+':= by '+'sor'+'ry\n'
for name,src in [('Challenge',challenge),('Solution',solution)]:
    (dst/(name+'.lean')).write_text(src+'\nend TopTwo\n')
(dst/'comparator.json').write_text(json.dumps(dict(challenge_module='Challenge',solution_module='Solution',theorem_names=['TopTwo.'+n for n in names],definition_names=['TopTwo.'+n for n in defs],permitted_axioms=['propext','Quot.sound','Classical.choice'],enable_nanoda=True),indent=2)+'\n')
(dst/'lakefile.toml').write_text('''name = "CondorcetTopTwo"
version = "0.1.0"
defaultTargets = ["Challenge", "Solution"]

[[lean_lib]]
name = "Challenge"
roots = ["Challenge"]

[[lean_lib]]
name = "Solution"
roots = ["Solution"]
''')
(dst/'lean-toolchain').write_text('leanprover/lean4:v4.36.0\n')
