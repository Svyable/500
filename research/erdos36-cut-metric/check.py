from itertools import product, combinations
from fractions import Fraction as F
def d(a,b): return int(a!=b)
def five(v): return sum(d(a,b) for a,b in combinations(v,2))
if max(map(five,product([0,1],repeat=5)))!=6: raise SystemExit("wrong cut cap")
def cut(x,L,t,h): return sum(d(x[i+t],x[i+t+h]) for i in range(L))
checked=0
for W in range(5,12):
    for x in product([0,1],repeat=W):
        for h in range(1,(W-1)//4+1):
            L=W-4*h
            lhs=sum(cut(x,L,a*h,(b-a)*h) for a,b in combinations(range(5),2))
            rhs=sum(five([x[i+j*h] for j in range(5)]) for i in range(L))
            if lhs!=rhs or lhs>6*L: raise SystemExit("window mismatch")
            checked+=1
m=lambda i,j:F(0) if i==j else F(5,8)
for i,j,k in product(range(5),repeat=3):
    if m(i,k)>m(i,j)+m(j,k) or m(i,j)+m(j,k)+m(i,k)>2: raise SystemExit("triangle")
if sum(m(i,j) for i,j in combinations(range(5),2))<=6: raise SystemExit("falsifier fails")
for x in product(range(-2,3),repeat=5):
    gram=sum(x[i]*x[j]*(1-2*m(i,j)) for i,j in product(range(5),repeat=2))
    decomp=sum(F((x[i]-x[j])**2,4) for i,j in combinations(range(5),2))
    if gram!=decomp or gram<0: raise SystemExit("Gram decomposition")
print("WINDOWS",checked,"CUT_CAP 6","FAKE_SUM 25/4","GRAM_CONTROLS 3125")
