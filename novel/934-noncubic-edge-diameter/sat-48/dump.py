import sys
from sat934 import build
from cases import make_extra
n=int(sys.argv[1]); case=sys.argv[2]; nofar=(sys.argv[3]!='control') if len(sys.argv)>3 else True
pool,cl,A=build(n,make_extra(n,case),nofar=nofar)
with open(f'cnf/{n}_{case}{"" if nofar else "_ctrl"}.cnf','w') as f:
    f.write(f'p cnf {pool.top} {len(cl)}\n')
    for c in cl: f.write(' '.join(map(str,c))+' 0\n')
# vertex map for edges
with open(f'cnf/{n}_{case}{"" if nofar else "_ctrl"}.amap','w') as f:
    for i in range(n):
        for j in range(i+1,n): f.write(f'{A(i,j)} {i} {j}\n')
print('dumped',n,case,nofar,pool.top,len(cl))
