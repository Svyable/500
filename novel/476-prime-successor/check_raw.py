"""Check the reduced formulas against the unreduced three-mark determinant sum.
This tests the contraction algebra, not the Latin count or existence of bases.
Run beside check_quadratic.py.  No finite test replaces the general proof.
"""
from itertools import permutations
from sympy import Matrix, ones
from check_quadratic import moment, t, b, u, O

# Index 3 represents any external image. The fifth slot of the table is
# arbitrary as the 3-by-3 inverse subblock has determinant zero.
def table(o, single, swap, path, cycle):
    return [
        [[0]*4 for _ in range(4)],
        [[0,0,0,swap], [0]*4, [cycle,0,0,path], [path,0,0,single]],
        [[0,cycle,0,path], [0]*4, [0]*4, [swap,path,0,single]],
        [[0,path,0,single], [0]*4, [path,swap,0,single], [single,single,0,o]],
    ]

def det(x,y,z):
    return (x[0]*(y[1]*z[2]-y[2]*z[1])
            -x[1]*(y[0]*z[2]-y[2]*z[0])
            +x[2]*(y[0]*z[1]-y[1]*z[0]))

def raw(cols, tv, bv, uv, ov):
    a = 2-4*tv
    single = 2*ov-tv
    weights = table(ov,single,2*tv-1,a-1+3*single,97)
    B,Y = ones(3),tv*ones(3)
    for c in cols:
        B[0,c],Y[c,0] = bv,uv
    # Realize these local blocks in mutually inverse 6-by-6 matrices.
    # The top 3 rows and left 3 columns suffice for the determinant sum.
    I = Matrix.eye(3)
    F = B.row_join(I).col_join((I-Y*B).row_join(-Y))
    G = Y.row_join(I).col_join((I-B*Y).row_join(-B))
    if (F*G-Matrix.eye(6)).applyfunc(lambda x: x.expand()) != Matrix.zeros(6):
        raise ArithmeticError("block inverse")
    rows = G.tolist()
    value = 0
    for i,j,k in permutations(range(6),3):
        w = weights[min(i,3)][min(j,3)][min(k,3)]
        value += w*F[0,i]*F[1,j]*F[2,k]*det(rows[i],rows[j],rows[k])
    return value

count = 0
for cols in ([],[0],[1],[2],[1,2]):
    expr = moment(cols)
    if (raw(cols,t,b,u,O)-expr).expand() != 0:
        raise ArithmeticError(("symbolic disagreement",cols))
    # A supplementary grid also exercises integer evaluation.
    from sympy import Poly
    from itertools import product
    poly = Poly(expr,t,b,u,O)
    for vals in product(range(-2,5),range(-1,2),range(-1,2),range(-1,2)):
        if raw(cols,*vals) != poly(*vals):
            raise ArithmeticError((cols,vals))
        count += 1
print("PASS: five polynomial identities and",count,"unreduced six-dimensional determinant comparisons")
