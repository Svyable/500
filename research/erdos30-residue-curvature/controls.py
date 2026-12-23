from itertools import combinations
from fractions import Fraction

def require(b, details):
    if not b:
        raise RuntimeError(details)

modes = 0
for q in range(1, 8):
    for E in range(1, 15):
        for H in range(15):
            for B in range(15):
                if E > H+B:
                    continue
                a = min(E, B)
                modes += 1
                atoms = [([Fraction(1,q)]*q, Fraction(E-a,E))]
                atoms += [([int(i==r) for i in range(q)], Fraction(a,q*E))
                          for r in range(q)]
                for values,w in atoms:
                    require(sum(values)==1 and w>=0, (q,E,H,B,values,w))
                require(sum(w for _,w in atoms)==1, atoms)
                require(all(sum(w*v[i] for v,w in atoms)==Fraction(1,q)
                            for i in range(q)), atoms)
                M = [[E*sum(w*v[r]*v[s] for v,w in atoms) for s in range(q)]
                     for r in range(q)]
                require(sum(M[i][i] for i in range(q))<=Fraction(H,q)+B, M)
                require(all(sum(row)==Fraction(E,q) for row in M), M)
                require(all(M[r][s]==Fraction(E-a+q*a*int(r==s),q*q)
                            for r in range(q) for s in range(q)), M)
                require(all(M[r][s]<=Fraction(H,q)
                            for r in range(q) for s in range(q) if r!=s), M)

def field(A, H, t):
    return sum(H-(t-x) for x in A if 0<=t-x<H)
def curvature(A, H, t):
    return field(A,H,t)-2*field(A,H,t-1)+field(A,H,t-2)

checks = 0
for k in range(5):
    for A in combinations(range(-3,7),k):
        for q in range(1,6):
            for H in range(q,13,q):
                for r in range(q):
                    B = [a for a in A if a%q==r]
                    for t in range(-3,20):
                        x=curvature(B,H,t)
                        y=H*B.count(t)-(H+1)*B.count(t-1)+B.count(t-H-1)
                        require(x==y,(B,H,t,x,y))
                        if t%q!=r and (t-1)%q!=r:
                            require(x==0,(B,H,t))
                        checks+=1
require(curvature([0],3,0)==3, 'ghost control')

energy_checks = 0
for k in range(6):
    for A in combinations(range(-6,10),k):
        for q in range(2,7):
            for H in range(q,19,q):
                for r in range(q):
                    B=[a for a in A if a%q==r]
                    e=sum(curvature(B,H,a)**2 for a in B)
                    require(e==H*H*len(B),(B,H,q,r,e))
                    # repeated marks: energy with multiplicity >= H^2 per mark
                    C=B+B[:1]
                    e2=sum(curvature(C,H,a)**2 for a in C)
                    require(e2>=H*H*len(C),(C,H,q,r,e2))
                    energy_checks+=1
# falsifiers: q=1 boundary and a corrupted energy identity must fail
require(curvature([0,1],3,1)!=3*[0,1].count(1),'q=1 boundary')
require(sum(curvature([0],3,a)**2 for a in [0])!=2*2*1,'corrupt H rejected')
print(f'{modes} nonnegative lift parameter cases; {checks} exact residue-curvature checks; '
      f'{energy_checks} exact curvature-energy checks')
