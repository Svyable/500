"""Independent constructive check. Each occurrence gets a separate shadow."""
import sys
from math import comb
from collections import Counter
m=int(sys.argv[1])
n=5*m+1
def insist(b):
    if not b: raise RuntimeError('invalid proof')
def elements(z):
    insist(0<z<1<<n)
    return [i for i in range(n) if z&(1<<i)]
def weight(z):
    return len(elements(z))+len(set(elements(z)) & {0,1,2})
omissions=1
support={0}
stats=Counter()
for line in open(sys.argv[2]):
    x,c,*tail=map(int,line.split())
    insist(1<=c<=5 and weight(x)<=m and all(weight(y)>m for y in tail))
    triggers=[x]*c+tail
    insist(len(triggers)==5 and not support.intersection(triggers))
    support.update(triggers)
    free=set(range(n))
    for z in triggers:
        shadow=[]
        for j in reversed(elements(z)):
            i=max(k for k in free if k<=j)
            free.remove(i)
            shadow.append(i)
        insist(sorted(shadow)==list(reversed(shadow)))
        insist(all(i<=j for i,j in zip(sorted(shadow),elements(z))))
    omissions+=1
    stats[c]+=1
D=sum(comb(3,j)*comb(n-3,k) for j in range(4) for k in range(m+1-2*j))
insist(omissions==D)
print(n, "upper",2**n-omissions,'omissions',omissions,'distinct nonempty masks',len(support)-1,'multiplicities',stats)
