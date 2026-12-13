"""Run the seven-of-nine cases. Supply a timeout in seconds per case."""
from pathlib import Path
from subprocess import run, TimeoutExpired
import sys

# Specialize the eight-word solver to omit both r and r+h.
source = Path("parallel.cpp").read_text()
for old,new in [
    ('int mult;', 'int mult,skip;'),
    ('cin>>s>>mult)', 'cin>>s>>mult>>skip)'),
    ('for(auto a:H){', 'for(auto a:H){bool drop=a==H.at(skip);'),
    ('if(a!=s)', 'if(!drop && a!=s)'),
    ('i<17;', 'i<16;'),
    ('20-st.size()', '21-st.size()'),
    ('17 fixed', '16 fixed'),
    ('2048', '4096')]:
    if old not in source: raise ValueError(old)
    source = source.replace(old,new)
if 'i<177147;' not in source: raise ValueError("wrong word count")
run(['g++','-std=c++17','-march=native','-O3','-x','c++','-','-o','seven'],
    input=source,text=True,check=True)
lines=run([sys.executable,'orbits.py'],capture_output=True,text=True,check=True).stdout
for line in lines.splitlines():
    for j in (1,3,4,5):
        case=f'{line} {j}'
        try:
            result=run(['./seven'],input=case+'\n',text=True,capture_output=True,
                       timeout=float(sys.argv[1]))
        except TimeoutExpired:
            print(case,'OPEN',flush=True)
            continue
        if result.returncode or 'done ' not in result.stdout:
            print(case,result.stdout,result.stderr)
            raise SystemExit(1)
        print(case,'excluded',result.stdout.split()[-1],flush=True)
