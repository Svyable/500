# Independent encoding B for: cubic graph on n vertices, no two edges with all four cross distances >= 4.
# Exact-equivalence distance variables, tree-based symmetry breaking (no BFS-parent ordering).
import sys, itertools
n=int(sys.argv[1]); case=sys.argv[2]
nv=0; cls=[]
def new():
    global nv; nv+=1; return nv
adj={}
for i in range(n):
    for j in range(i+1,n): adj[(i,j)]=new()
def A(i,j): return adj[(min(i,j),max(i,j))]
def amo_alo3(lits):
    # exactly 3 by sequential counter
    global cls
    k=3; m=len(lits)
    s=[[new() for _ in range(k+1)] for _ in range(m)]
    # s[i][j]: at least j of first i+1 lits true (j=1..k+1)
    for i,x in enumerate(lits):
        for j in range(1,k+2):
            # forward: s[i][j] <- s[i-1][j] or (s[i-1][j-1] and x)
            if i>0: cls.append([-s[i-1][j-1],s[i][j-1]])
            if j==1: cls.append([-x,s[i][0]])
            elif i>0: cls.append([-s[i-1][j-2],-x,s[i][j-1]])
            # backward
            if i==0:
                if j==1: cls.append([-s[0][0],x])
                else: cls.append([-s[0][j-1]])
            else:
                if j==1: cls.append([-s[i][0],s[i-1][0],x])
                else:
                    cls.append([-s[i][j-1],s[i-1][j-1],s[i-1][j-2]])
                    cls.append([-s[i][j-1],s[i-1][j-1],x])
    cls.append([s[m-1][2]]); cls.append([-s[m-1][3]])
for v in range(n): amo_alo3([A(v,w) for w in range(n) if w!=v])
R2={}; R3={}
for i,j in itertools.combinations(range(n),2):
    r=new(); R2[(i,j)]=r; terms=[A(i,j)]
    for k in range(n):
        if k in (i,j): continue
        p=new(); cls+=[[-p,A(i,k)],[-p,A(k,j)],[p,-A(i,k),-A(k,j)]]; terms.append(p)
    cls.append([-r]+terms)
    for t in terms: cls.append([r,-t])
def r2(i,j): return R2[(min(i,j),max(i,j))]
for i,j in itertools.combinations(range(n),2):
    r=new(); R3[(i,j)]=r; terms=[r2(i,j)]
    for k in range(n):
        if k in (i,j): continue
        p=new(); cls+=[[-p,A(i,k)],[-p,r2(k,j)],[p,-A(i,k),-r2(k,j)]]; terms.append(p)
    cls.append([-r]+terms)
    for t in terms: cls.append([r,-t])
def r3(i,j): return R3[(min(i,j),max(i,j))]
E=list(itertools.combinations(range(n),2))
for (a,b),(c,d) in itertools.combinations(E,2):
    if len({a,b,c,d})<4: continue
    cls.append([-A(a,b),-A(c,d),r3(a,c),r3(a,d),r3(b,c),r3(b,d)])
V=range(n)
def forbid_cycles(L):
    for c in itertools.permutations(V,L):
        if c[0]==min(c) and c[1]<c[-1]:
            cls.append([-A(c[i],c[(i+1)%L]) for i in range(L)])
def unit(i,j): cls.append([A(i,j)])
# radius-2 tree from vertex 0 (valid when girth>=5): 0-1,2,3 ; 1-4,5 ; 2-6,7 ; 3-8,9
tree2=[(0,1),(0,2),(0,3),(1,4),(1,5),(2,6),(2,7),(3,8),(3,9)]
if case=='g3':
    unit(0,1); unit(0,2); unit(1,2)
elif case=='g4':
    forbid_cycles(3); unit(0,1); unit(0,2); unit(1,3); unit(2,3)
elif case=='g5':
    forbid_cycles(3); forbid_cycles(4); [unit(*e) for e in tree2]; unit(4,6)
elif case=='g6c':
    forbid_cycles(3); forbid_cycles(4); forbid_cycles(5); [unit(*e) for e in tree2]; unit(4,10); unit(6,10)
elif case=='g7':
    # radius-3 tree from 0: children of 4..9 are 10..21
    forbid_cycles(3); forbid_cycles(4); forbid_cycles(5); forbid_cycles(6)
    [unit(*e) for e in tree2]
    for k,p in enumerate(range(4,10)): unit(p,10+2*k); unit(p,11+2*k)
with open(f'cnfB/{n}_{case}.cnf','w') as f:
    f.write(f'p cnf {nv} {len(cls)}\n')
    for c in cls: f.write(' '.join(map(str,c))+' 0\n')
with open(f'cnfB/{n}_{case}.amap','w') as f:
    for (i,j),v in adj.items(): f.write(f'{v} {i} {j}\n')
print('B',n,case,nv,len(cls))
