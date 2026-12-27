from itertools import combinations, product
def need(x):
    if not x: raise RuntimeError("control failed")
F = range(5)
three = [set(s) for s in combinations(F,3)]
counts = []
for S,T,u,v,t in product(three,three,range(1,5),range(1,5),F):
    counts.append(sum((u*x+v*y)%5 == t for x,y in product(S,T)))
need(len(counts)==8000 and min(counts)==1)
# Actual singular [[2,1],[3,4]]; all affine shifts and all prescribed sums.
need((2*4-3)%5 == 0)
scount=0
for a0,a1,b0,b1,t in product(F, repeat=5):
    scount+=1
    need(any((x+y)%5 == t and x != a0 and y != a1
        and (2*x+y+b0)%5 and (3*x+4*y+b1)%5 for x,y in product(F,repeat=2)))
# GF(4) as two binary bits; addition is xor. For t=0 the two
# coordinates must coincide; their allowed pairs are complementary.
need(not any((x^y)==0 and x not in (0,1) and y not in (2,3)
    for x,y in product(range(4),repeat=2)))
print("8000 weighted F5 pair grids, sharp minimum 1; 3125 singular affine shifts+aggregates; GF4 prescribed failure")
