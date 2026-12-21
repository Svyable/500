"""Direct cyclic convolution and least-period checks for the deletion witnesses."""
from math import gcd, prod
from itertools import combinations

def check(a, b, axes):
    m = a*b
    mod = (a,b,*axes)
    assert a >= 2 and b >= 3 and axes[0]%2 and len(axes)>=4
    assert all(gcd(i,j)==1 for i,j in combinations(mod,2))
    P = prod(mod)
    def unit(d):
        return (P//d)*pow(P//d,-1,d)%P
    I,J,X,Y,W,*Z = map(unit,mod)
    tiles = [{(i*I+j*J+(0 if i else u)+(0 if j else v))%P
              for i in range(a) for j in range(b)}
             for u,v in [(X,Y),(0,W),*((z,0) for z in Z)]]
    assert all(len({t%m for t in T})==m for T in tiles)
    for omit in range(len(tiles)):
        C = set()
        for t in range(0,P,m):
            x,y,w,*z = [t%d for d in axes]
            if omit==0:
                p,q = w==y==0, x==0 and not any(z)
            elif omit==1:
                p,q = w==y==0, w!=0 and x==0 and not any(z)
            else:
                active = z.pop(omit-2)
                p,q = active==w==y==0, active!=0 and x==0 and not any(z)
            C.add((t+p*I+q*J)%P)
        assert len(C)==P//m
        # Any nontrivial stabilizer contains a subgroup of prime order.
        d,r=2,P
        while d*d<=r:
            if r%d==0:
                assert any((c+P//d)%P not in C for c in C)
                while r%d==0:
                    r//=d
            d+=1
        if r>1:
            assert any((c+P//r)%P not in C for c in C)
        for i,T in enumerate(tiles):
            assert (len({(t+c)%P for t in T for c in C})==P)==(i!=omit)
    print(m, P, len(tiles), 'deletions passed')

if __name__=='__main__':
    for case in [(2,5,[3,7,11,13]),(3,5,[7,2,11,13]),
                 (4,5,[3,7,11,13]),(5,7,[3,2,11,13]),
                 (2,3,[5,7,11,13,17]),(4,9,[5,7,11,13])]:
        check(*case)
