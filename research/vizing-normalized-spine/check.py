"""Independent finite controls; all checks survive Python -O."""
from itertools import product,combinations
from fractions import Fraction
from math import sqrt
def check_graph(V,C,dom):
    for a,b in product(V,repeat=2):
        if C(a,b)!=C(b,a) or not C(a,a):
            raise SystemExit("closed relation is not a graph")
    for a,b,c in product(V,repeat=3):
        if not any(C(w,a) and C(w,b) and C(w,c) for w in V):
            raise SystemExit("missing common neighbour")
    for j in range(dom):
        for S in combinations(V,j):
            if all(any(C(a,w) for a in S) for w in V):
                raise SystemExit("smaller dominating set")
    if not any(all(any(C(a,w) for a in S) for w in V)
               for S in combinations(V,dom)):
        raise SystemExit("missing dominating set")
    # For every triple of weighted tokens, repetition is permitted.
    # A common neighbour rules out three units of total packing weight.
    print("GRAPH CONTROL",len(V),"domination",dom,"common triples",len(V)**3)
check_graph(list(range(4)),lambda a,b:(a+2)%4!=b,2)
check_graph(list(range(1,16)),lambda a,b:a==b or (a&b).bit_count()%2==0,3)

# Disjoint union adds all three underlying counts; ratios lie on the
# diagonal. These are exact rationals, with the irrational target
# bracket used only to display closeness.
t=(9-sqrt(21))/10
c=(39-sqrt(21))/50
ratio=(3*t-1)/(1-2*t)
for n in (10,100,1000,10000):
    m=round(n*ratio)
    z=Fraction(m+n,2*m+3*n)
    hz=2*z-z*z
    fz=Fraction(3,4)-z/4+z*z/4
    if not (Fraction(1,3)<=z<=Fraction(1,2)):
        raise SystemExit("ratio out of range")
    print("MIXTURE",m,n,str(z),"deviation",abs(float(z)-t),"scalar",float(max(hz,fz))-c)
