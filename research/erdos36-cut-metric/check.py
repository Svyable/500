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

# Four patterns with pair-uniform prefix and suffix but opposite triple parity.
fake=[(a,b,a^b,1-a) for a,b in product([0,1],repeat=2)]
for i,j in combinations(range(3),2):
    for u,v in product([0,1],repeat=2):
        if sum(w[i]==u and w[j]==v for w in fake)!=1: raise SystemExit("prefix pair")
        if sum(w[i+1]==u and w[j+1]==v for w in fake)!=1: raise SystemExit("suffix pair")
if any(sum(w[:3])%2!=0 or sum(w[1:])%2!=1 for w in fake):
    raise SystemExit("higher marginal falsifier")
for W in range(4,10):
    for x in product([0,1],repeat=W):
        for s in range(1,(W-1)//3+1):
            L=W-3*s
            for u in product([0,1],repeat=3):
                q=lambda i: int(tuple(x[i+j*s] for j in range(3))==u)
                if sum(q(i) for i in range(L))+sum(q(L+j) for j in range(s)) != sum(q(i+s) for i in range(L))+sum(q(j) for j in range(s)):
                    raise SystemExit("word conservation")
print("FULL WORD FLOW AND 4-PATTERN PAIRWISE FALSIFIER PASS")

# Seven-point witness: exact LDL verifier and all low-norm odd guards.
pairs=list(combinations(range(7),2))
nums=(2,1,2,1,1,2,2,1,1,2,1,2,1,1,2,1,2,1,2,2,1)
Z=[[F(3) if i==j else F(0) for j in range(7)] for i in range(7)]
for (i,j),z in zip(pairs,nums): Z[i][j]=Z[j][i]=F(3-2*z)
# R=Z/3 is at least (1/16) I. Exact rational LDL.
B=[[Z[i][j]/3-(F(1,16) if i==j else 0) for j in range(7)] for i in range(7)]
L=[[F(int(i==j)) for j in range(7)] for i in range(7)]
D=[]
for i in range(7):
    d=B[i][i]-sum(L[i][k]**2*D[k] for k in range(i))
    if d<=0: raise ValueError("PSD failure")
    D.append(d)
    for j in range(i+1,7):
        L[j][i]=(B[j][i]-sum(L[j][k]*L[i][k]*D[k] for k in range(i)))/d
for i,j in product(range(7),repeat=2):
    if sum(L[i][k]*D[k]*L[j][k] for k in range(7))!=B[i][j]: raise ValueError("LDL identity")
zi=[[int(x) for x in row] for row in Z]
count=0
for b in product(range(-3,4),repeat=7):
    sq=sum(t*t for t in b)
    if sum(b)%2==0 or sq>=16: continue
    q=3*sq+2*sum(zi[i][j]*b[i]*b[j] for i,j in pairs)
    if q<3 or q%4!=3: raise ValueError("odd guard")
    count+=1
if count!=39636: raise ValueError("guard count")
E=[(i,j,1) for i,j in combinations(range(4),2)]+[(4,5,1),(4,6,1),(5,6,-1),(0,5,-1),(2,5,-1),(1,6,-1),(3,6,-1)]+[(i,4,-2) for i in range(4)]
if max(sum(w*int(b[i]!=b[j]) for i,j,w in E) for b in product([0,1],repeat=7))!=0: raise ValueError("cut cap")
score=sum(w*F(nums[pairs.index((i,j))],3) for i,j,w in E)
if score!=F(1,3): raise ValueError("nonhypermetric witness")
print("FULL ODD GUARD SEPARATION",count,"GR7 SCORE",score)

# Exact finite-state telescoping tariff on full valid-pair chains.
coeff=(4,-7,-6,1,2,1)
potential=(2,-3,1,-12,-6,3,-15,-14,-6,-1,3,0,-24,-5,-23,-10,
           -1,-10,4,-11,-1,4,-2,-3,-15,-12,4,-1,-21,-4,-8,1)
def V(word):
    j=sum(b*2**(5-i) for i,b in enumerate(word))
    return potential[min(j,63-j)]
def full_score(word):
    return sum(w*sum(int(word[i]!=word[i+k]) for i in range(len(word)-k))
               for k,w in enumerate(coeff,1))
for word in product([0,1],repeat=6):
    if not full_score(word)<=V(word)<=4: raise ValueError("initial potential")
    for b in (0,1):
        inc=sum(w*int(word[-k]!=b) for k,w in enumerate(coeff,1))
        if inc>V(word[1:]+(b,))-V(word): raise ValueError("append potential")
maxima=[max(map(full_score,product([0,1],repeat=n))) for n in range(16)]
if maxima!=[0,0,4,8,6]+[4]*11: raise ValueError("length boundary")
print("SUFFIX POTENTIAL 192 CHECKS; SHARP CHAIN CAP 4 FOR LENGTH >=5")

# Independent exact-rational spin-bin controls at incomplete residue blocks.
from fractions import Fraction
from random import Random
_rng = Random(360025)
_coeff = (4,-7,-6,1,2,1)
_spin_cases = 0
for _s in range(1,9):
    for _N in range(5*_s,8*_s+1):
        for _trial in range(25):
            _z = [Fraction(_rng.randrange(-8,9),8) for _ in range(_N)]
            _score = sum(c*sum((1-_z[i]*_z[i+k*_s])/2
                               for i in range(max(0,_N-k*_s)))
                         for k,c in enumerate(_coeff,1))
            if _score>4*_s:
                raise SystemExit("fractional stride bound failed")
            _spin_cases += 1
print("EXACT FRACTIONAL SPIN STRIDE CONTROLS",_spin_cases)
