"""Direct modular addition and stabilizer checks for the two overlapping facets."""
from math import prod

for A, B, u, v, L in [(2,3,5,7,11),(3,5,7,11,2),(4,5,3,7,11),(2,7,3,5,11)]:
    M = u*v
    mod = (A,B,M,L)
    P = prod(mod)
    def lift(i,j,x,y):
        return sum(t*(P//d)*pow(P//d,-1,d) for t,d in zip((i,j,x,y),mod)) % P
    for r in (u,v):
        C = {lift(int(x%r==0 and y==0),int(x==1),x,y)
             for x in range(M) for y in range(L)}
        for p in range(2,P+1):
            if P%p==0 and all(p%d for d in range(2,int(p**0.5)+1)):
                assert any((c+P//p)%P not in C for c in C)
        for a in (u,0,v):
            T = {lift(i,j,-a*(i==0),-(j==0)) for i in range(A) for j in range(B)}
            assert len(T)==A*B
            assert (len({(t+c)%P for t in T for c in C})==P)==(a%r==0)
    print(A*B,P,"passed")
