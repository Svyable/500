"""Rebuild and check every comparison, including a positive control at size 36."""
from pathlib import Path
from subprocess import run
from itertools import combinations
from concurrent.futures import ThreadPoolExecutor
from tempfile import TemporaryDirectory
import os
import sys

def check(ok, detail):
    if not ok:
        raise RuntimeError(detail)

def build(src, dest):
    run(['g++','-std=c++17','-O3','-march=native','--param=ggc-min-expand=10','--param=ggc-min-heapsize=16384',src,'-o',dest],check=True)

os.chdir(Path(__file__).resolve().parent)
reps = run([sys.executable, 'orbits.py'], text=True, capture_output=True, check=True).stdout.splitlines()
check(len(reps)==30 and sum(int(x.split()[1]) for x in reps)==5712, 'representatives')
with TemporaryDirectory() as tmp:
    root=Path(tmp)
    binary=root/'solver'
    build('TripleFive.cpp',binary)
    for mode,n in [('55',14)]:
        def solve(line):
            r=run([binary,mode],input=line+'\n',text=True,capture_output=True)
            if r.returncode:
                raise RuntimeError((line,r.returncode,r.stdout,r.stderr))
            rows=r.stdout.splitlines()
            check(len(rows)==n and len({x.split()[1] for x in rows})==n, line)
            return rows
        with ThreadPoolExecutor(max_workers=4) as executor:
            rows=sorted(x for batch in executor.map(solve,reps) for x in batch)
        check(rows==Path('results555.txt').read_text().splitlines(),mode)
        print(mode, len(rows), 'rows verified',flush=True)

    # Hold the same first five members of the second block as in the seed.
    src=Path('TripleFive.cpp').read_text()
    for old,new in [('int need=13-st','int need=12-st'),('R.count()>=18','R.count()>=17'),
                    ('Z.size()>=13','Z.size()>=12'),('assert(masks.size()==14);','masks={480};')]:
        check(src.count(old)==1,old)
        src=src.replace(old,new)
    (root/'control.cpp').write_text(src)
    build(root/'control.cpp',root/'control')
    c=Path('code36.txt').read_text().split()
    rep=''.join(str((int(a)-int(b))%3) for a,b in zip(c[9],c[0]))
    r=run([root/'control','55'],input=rep+' 1\n',text=True,capture_output=True)
    words=r.stdout.split()
    check(r.returncode==1 and len(set(words))==len(words)==36,'control size')
    check(all(len(w)==11 and set(w)<=set('012') for w in words),'control alphabet')
    check(all(any(len(set(t))==3 for t in zip(*triple))
              for triple in combinations(words,3)), 'control triples')
    print('36-word control verified')
