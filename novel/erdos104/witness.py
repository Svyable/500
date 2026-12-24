"""Independent integer check of three finite general-position configurations."""
from itertools import combinations, product
from math import lcm

def verify(k):
    # Rational unit vectors, stereographic parameter t.
    ts = [2, 5, 9, 17, 28, 47, 70, 103, 137][:3*k]
    d = lcm(*(1+t*t for t in ts))
    v = [((1-t*t)*(d//(1+t*t)), 2*t*(d//(1+t*t))) for t in ts]
    p = [tuple(sum(bit*w for b in range(k)
                   for bit,w in zip(word[b],axis[3*b:3*b+3]))
               for axis in zip(*v))
         for word in product([(0,0,0),(1,1,0),(1,0,1),(0,1,1)], repeat=k)]
    assert len(set(p)) == 4**k
    count = 0
    for i,j,l in combinations(range(len(p)),3):
        x,y = p[i]
        a,b = p[j][0]-x,p[j][1]-y
        c,e = p[l][0]-x,p[l][1]-y
        det = 2*(a*e-b*c)
        assert det, ('collinear',i,j,l)
        u,w = a*a+b*b,c*c+e*e
        h,r = u*e-b*w,a*w-c*u
        # Relative circumcentre (h,r)/det, in units of 1/d.
        count += (h*h+r*r == d*d*det*det)
        for m in range(l+1,len(p)):
            z,t = p[m][0]-x,p[m][1]-y
            assert det*(z*z+t*t) != 2*(h*z+r*t), ('cyclic',i,j,l,m)
    print(len(p), count)
    assert count >= k*4**k

for k in range(1,4):
    verify(k)
