"""Compute the signed support via reduced Latin squares, independently of check_sparse."""
from check_cycles import enumerate_signed, sign
from itertools import permutations
from collections import Counter

def mul(u,v):
    a,b=u
    c,d=v
    # x^2 = x - 1
    return ((a*c-b*d)%5,(a*d+b*c+b*d)%5)

def dot(weight,coeff):
    return tuple(sum(w*c[j] for w,c in zip(weight,coeff))%5 for j in (0,1))

def test():
    if any((x*x-x+1)%5==0 for x in range(5)):
        raise ValueError('Reducible polynomial')
    I=(1,0)
    x=(0,1)
    B=((I,I,I),(x,(1,1),I),((4,1),x,I))
    C=[]
    perms=list(permutations(range(3)))
    for p in perms:
        z=(sign(p),0)
        for i,j in enumerate(p):
            z=mul(z,B[i][j])
        C.append(z)
    if dot([1]*6,C)!=I or len([z for z in C if z!=(0,0)])!=6:
        raise ValueError('Determinant or support')
    n,M=enumerate_signed(6)
    if n!=9408 or sum(w%5!=0 for w in M.values())!=225:
        raise ValueError('Latin control')
    scores={}
    for p in permutations(range(6)):
        f=[M[tuple(t[i] if i<3 else i for i in p)] for t in perms]
        scores[p]=dot(f,C)
    hist=Counter(scores.values())
    if hist[(0,0)]!=498:
        raise ValueError(hist)
    print('Signed determinant terms in lexicographic order',C)
    print('Reduced squares',n,'original support',225,'new support',720-hist[(0,0)])
    print('Scores as (constant, linear coefficient)',sorted(hist.items()))
    # A left S3 orbit is determined by the positions of labels 3,4,5.
    groups={}
    for p,y in scores.items():
        key=tuple(p.index(i) for i in (3,4,5))
        a,b=groups.get(key,(0,0))
        groups[key]=(a+int(M[p]%5!=0),b+int(y!=(0,0)))
    print('Old and new nonzero counts per orbit',sorted(Counter(groups.values()).items()))
if __name__=='__main__':
    test()
