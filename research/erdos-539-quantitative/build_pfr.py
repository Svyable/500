from pathlib import Path
import subprocess, re, os, sys
from concurrent.futures import ThreadPoolExecutor,wait,FIRST_COMPLETED
root=Path(__file__).resolve().parent
roots=[root/'pfrsrc',root/'addcombi']
deps={}; paths={}; ext=set()
def visit(m):
 if m in deps or m in ext:return
 p=next((r/(m.replace('.','/')+'.lean') for r in roots if (r/(m.replace('.','/')+'.lean')).exists()),None)
 if p is None:ext.add(m);return
 paths[m]=p
 im=[]
 for line in p.read_text().splitlines():
  if re.match(r'^(?:public |private |meta )*import ',line):
   im+=line.split('import ',1)[1].split()
 deps[m]=im
 for x in im:visit(x)
visit('PFR.WeakPFR')
if len(paths)!=52: raise RuntimeError(f'unexpected dependency DAG: {len(paths)}')
if len(sys.argv)>1 and sys.argv[1]=='imports':
 print(' '.join(sorted(ext)));sys.exit(0)
done=set(m for m,p in paths.items() if p.with_suffix('.olean').is_file())
left=set(paths)-done
env=os.environ.copy()
env['LEAN_PATH']=env.get('LEAN_PATH','')+':'+':'.join(map(str,roots))
def build(m):
 p=paths[m]
 out=p.with_suffix('.olean')
 log=root/('pfr-'+m+'.log')
 with log.open('w') as stream:
  status=subprocess.run(['lean','-j','1','-DwarningAsError=true','-o',str(out),str(p)],cwd=next(r for r in roots if p.is_relative_to(r)),env=env,stdout=stream,stderr=subprocess.STDOUT).returncode
 if status:
  print('FAIL',m,flush=True)
  if out.exists():out.unlink()
  print(log.read_text()[-4000:],flush=True)
  raise RuntimeError(m)
 print('PASS',m,flush=True)
 return m
print('PFR source DAG',len(paths),'modules, existing',len(done),flush=True)
with ThreadPoolExecutor(max_workers=2) as pool:
 jobs={}
 while left or jobs:
  for m in sorted(left):
   if len(jobs)>=2:break
   if all(x in done or x in ext for x in deps[m]):
    jobs[pool.submit(build,m)]=m;left.remove(m)
  if not jobs:raise RuntimeError('cycle')
  completed,_=wait(jobs,return_when=FIRST_COMPLETED)
  for f in completed:
   done.add(f.result());del jobs[f]
print('All 52 PFR modules compiled',flush=True)
