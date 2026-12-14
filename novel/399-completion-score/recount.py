"""Exact quantization of the completion statistic, and cross-check of the tables."""
import sys
from collections import Counter
from bisect import bisect_right
from math import factorial
from pathlib import Path
from verify import require, ROOT, N, load_counts
def thresholds(d):
    # For power b, cut at M*r^(2b-1), r approx exp(1/40).
    a,c=10253151205,10**10
    mult=20218823048*10**(8*(14-d))*10769285**d
    return [(mult*a**(2*b-1)//(c**(2*b-1)*47684597**d)) if b>0 else
            (mult*c**(1-2*b)//(a**(1-2*b)*47684597**d)) for b in range(-100,102)]
def tally(lines):
    coeff=Counter()
    weights=[[93975989**(14-d-a)*10**(8*a) for a in range(15-d)] for d in range(15)]
    levels=[thresholds(d) for d in range(15)]
    masses=Counter()
    sizes=Counter()
    n=0
    for line in lines:
        mass,d,*z=map(int,line.split())
        require(0<=d<=14 and len(z)==(d+1)*(15-d) and mass>0 and min(z)>=0,'malformed graph row')
        patterns=[0]*(15-d)
        for j,v in enumerate(z):patterns[j%(15-d)]+=v
        # integer numerator of the weighted third-word count
        score=sum(x*y for x,y in zip(patterns,weights[d]))
        # Strict inequality against the floor is equivalent to strict inequality
        # against the unrounded threshold for this integral numerator.
        k=bisect_right(levels[d],score-1)-101
        require(-100<=k<=100,'score outside table')
        masses[d]+=mass
        sizes[d,k]+=mass
        for j,v in enumerate(z):
            if v:
                i,a=divmod(j,15-d)
                coeff[a,14-d-a,i,d-i,k]+=mass*v
        n+=1
    require(n==193922 and sum(masses.values())==N==72*factorial(14)//144,'pair class count')
    require(Counter({(d,k):v for (a,b,d,e,k),v in coeff.items() if b==e==0})==sizes,'pair projection')
    pooled=Counter()
    for (a,b,c,d,k),v in coeff.items():pooled[a,b,c,d,0]+=v
    require(pooled==load_counts(True)[4],'unscored table disagreement')
    print(n,'pair classes;',len(coeff),'scored coefficients;',len(pooled),'independent unscored coefficients',file=sys.stderr)
    for row in sorted(coeff):print(*row,coeff[row])
if __name__=='__main__':tally(sys.stdin)
