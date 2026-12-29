from fractions import Fraction as Q
from math import isqrt
for row in open('counts.txt'):
    m,k,first,steps,leaves,depth,*counts=map(int,row.split())
    n=m*(k+1)
    a,b=Q(1,2**k),1-Q(1,2**k)
    if not first: b=Q(1)
    masses=[Q(c,2**n) for c in counts]
    law=[b**m/2**m]+[a*(b**i if first else Q(1,2**(i+1))) for i in range(m)]
    law.extend(b**(m-1)/2**(i+j+2) for i in range(m) for j in range(k))
    if law!=masses: raise ValueError('path mass disagrees')
    loads=[masses[0]+sum(masses[m+1+k*i:m+1+k*(i+1)]) for i in range(m)]
    loads.extend(masses[i+1]+masses[m+1+k*i+j] for i in range(m) for j in range(k))
    S=10**18
    def root(q): return isqrt(q.numerator*S*S//q.denominator)
    numer=S+sum(map(root,loads))
    denom=sum(map(root,masses))
    low=Q(numer,denom+n+1)
    high=Q(numer+n,denom)
    above=(first==1 and m==13)
    if not (low>1 and ((low-1)**2>2 if above else (high-1)**2<2)): raise ValueError('threshold error')
    print(m,k,'blocks first' if first else 'selectors first',steps,'resolutions',leaves,'leaves',depth,'deepest')
    print('exact interval',low,high,'approx',float(low))
print('All tree and threshold checks passed.')
