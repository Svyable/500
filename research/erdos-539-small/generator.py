from itertools import permutations,combinations,product
import sys
n,q,m=6,5,4
V={}; C=[]
def v(*a):
    if a[0]=='L':
        _,i,j,l=a; return 1+i*30+j*5+l
    if a[0]=='R':
        _,c,l,k=a; return 1+180+c*20+l*4+(k-1)
    _,c,i,j,k=a; return 1+260+c*144+i*24+j*4+(k-1)
def cl(*a):C.append(a)
pairs=list(product(range(n),repeat=2))
for i,j in pairs:
    cl(*(v('L',i,j,l) for l in range(q)))
    for a,b in combinations(range(q),2):cl(-v('L',i,j,a),-v('L',i,j,b))
for i,j in pairs:
    if i>j:
        for a in range(q):
            for b in range(a,q):cl(-v("L",i,j,a),-v("L",j,i,b))
for c in range(m):
    def R(l,k):return v('R',c,l,k)
    def T(i,j,k):return v('T',c,i,j,k)
    for l in range(q):
        for k in range(1,q):
            if l==0:cl(-R(l,k))
            if k>1:cl(-R(l,k),R(l,k-1))
    for i,j in pairs:
        for k in range(1,q):
            for l in range(q):
                p=v('L',i,j,l)
                cl(-p,-T(i,j,k),R(l,k));cl(-p,T(i,j,k),-R(l,k))
        cl(-T(i,j,1),-T(j,i,1))
    for i,j,k in product(range(n),repeat=3):
        # if i<=j<=k then i<=k
        cl(T(i,j,1),T(j,k,1),-T(i,k,1))
        # strict nesting i>j>k => d(i,k)>d(i,j) and d(i,k)>d(j,k)
        for l in range(1,q):
            for a,b in [(i,j),(j,k)]:
                if l<q-1:cl(-T(i,j,1),-T(j,k,1),-T(a,b,l),T(i,k,l+1))
                else:cl(-T(i,j,1),-T(j,k,1),-T(a,b,l))
        # i=j => equal positive differences towards and from k
        for l in range(1,q):
            for a,b,d,e in [(i,k,j,k),(k,i,k,j)]:
                cl(T(i,j,1),T(j,i,1),-T(a,b,l),T(d,e,l))
    cl(R(c+1,1))
with open('e539cert/python.cnf','w') as out:
    print('p cnf',836,len(C),file=out)
    for l in C: print(*l,0,file=out)
print(836,len(C))
