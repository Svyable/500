# Independent finite arithmetic controls, no proof role.
from itertools import product

def need(condition):
    if not condition:
        raise RuntimeError("control failed")

F = range(5)
NZ = range(1, 5)
matrices = 0
cases = 0
affine_total = 0
homogeneous_total = 0
for a,b,c,d in product(F, repeat=4):
    if (a*d-b*c)%5 == 0:
        continue
    matrices += 1
    for u,v in product(F, repeat=2):
        cases += 1
        affine = [(x,y) for x,y in product(NZ, repeat=2)
                  if (a*x+b*y+u)%5 and (c*x+d*y+v)%5]
        lifted = [(x,y,w) for x,y,w in product(NZ, repeat=3)
                  if (a*x+b*y+u*w)%5 and (c*x+d*y+v*w)%5]
        need(bool(affine))
        normal = [(x*pow(w,-1,5)%5,y*pow(w,-1,5)%5,w) for x,y,w in lifted]
        need(set(normal) == {(x,y,w) for x,y in affine for w in NZ})
        affine_total += len(affine)
        homogeneous_total += len(lifted)
need((matrices,cases,affine_total,homogeneous_total)==(480,12000,122880,491520))
A = ((0,1,1),(1,0,1),(1,1,0))
need((A[0][0]*(A[1][1]*A[2][2]-A[1][2]*A[2][1])
    -A[0][1]*(A[1][0]*A[2][2]-A[1][2]*A[2][0])
    +A[0][2]*(A[1][0]*A[2][1]-A[1][1]*A[2][0]))%5 == 2)
def coefficients(rows):
    p={(0,0,0):1}
    for row in rows:
        q={}
        for e,c in p.items():
            for i,z in enumerate(row):
                t=tuple(x+(i==j) for j,x in enumerate(e))
                q[t]=q.get(t,0)+c*z
        p=q
    return p
need(coefficients(A)[(1,1,1)]==2)
need(coefficients(A+A)[(2,2,2)]==10)
print("480 matrices; 12000 shifts; 122880 affine and 491520 lifted witnesses; balanced-square mutant rejected")
