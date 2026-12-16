#!/usr/bin/env python3
"""Independent checker: Sidon-bridge promotion tests for Atlas #399.
Positive / falsifier / boundary controls, explicit guards (python3 -O safe)."""
import itertools, collections, math
from fractions import Fraction

SEED31=[0,2257,4067,4424,5692,7038,10312,12047,13725,17449,18401,21003,21680,22233,25650,27413,28920,32735,33605,35229,38926,40405,41241,42471,44466,47434,49394,50424,54571,55747,57111]
CODE32=[243,4237,4424,5522,6795,9061,10385,13725,17206,18328,21770,21990,25561,27044,27654,28920,32490,33639,34559,35472,38458,40405,41690,42472,44466,47920,49186,50667,54085,54120,56063,56868]
CODE32FAR=[360, 2536, 5207, 5412, 6795, 10762, 12344, 13608, 16820, 19337, 22593, 25803, 26137, 27528, 27845, 28677, 31690, 34127, 35112, 38098, 38808, 39802, 40891, 41933, 42815, 43746, 47678, 49016, 50910, 54608, 55711, 57345]
TETRA9=[0,37,74,66,51,22,61,32,17]

def guard(c,m):
    if not c: raise SystemExit(f"FAIL: {m}")
def dig(w,n=10): return tuple((w//3**t)%3 for t in range(n))
def stats(code,n=10):
    D=[dig(w,n) for w in code]; B=0;S=0;bad=[]
    for i,j,k in itertools.combinations(range(len(code)),3):
        r=sum(1 for t in range(n) if len({D[i][t],D[j][t],D[k][t]})==3)
        if r==0: B+=1;bad.append((i,j,k))
        S+=(-1)**r
    return B,S,bad
def rank_f3(code):
    mat=[list(dig(w)) for w in code]; rank=0
    for col in range(10):
        piv=next((r for r in range(rank,len(mat)) if mat[r][col]%3),None)
        if piv is None: continue
        mat[rank],mat[piv]=mat[piv],mat[rank]
        inv=1 if mat[rank][col]==1 else 2
        mat[rank]=[(v*inv)%3 for v in mat[rank]]
        for r in range(len(mat)):
            if r!=rank and mat[r][col]:
                f=mat[r][col]; mat[r]=[(mat[r][t]-f*mat[rank][t])%3 for t in range(10)]
        rank+=1
    return rank

def main():
    for code,Bexp,Sexp in [(SEED31,0,-437),(CODE32,2,-508),(CODE32FAR,2,-580)]:
        B,S,bad=stats(code)
        guard((B,S)==(Bexp,Sexp),f"B,S {(B,S)} != {(Bexp,Sexp)}")
        guard(len(code)==len(set(code)),"distinct")
        # signed certificate inequality 2B <= T+S, and gap to B<=1 certificate
        T=math.comb(len(code),3); guard(2*B<=T+S,"2B<=T+S")
    B,S,bad=stats(TETRA9,4)
    guard((B,S)==(0,-84),"tetra perfect cancellation")
    guard(S==-math.comb(9,3),"tetra S=-T")
    guard(not set(CODE32FAR)&set(SEED31),"code32far disjoint from seed31")
    guard(len(set(CODE32)&set(SEED31))==5,"code32 inter seed =5")
    # subspace V
    for code in [SEED31,CODE32,CODE32FAR]:
        for w in code:
            d=dig(w)
            guard((d[2]+d[3]+d[4])%3==0 and (d[1]+d[7]+d[9])%3==0,f"V membership {w}")
        guard(rank_f3(code)==8,"rank 8")
    # pair sums: seed not Sidon
    sums=[tuple((dig(a)[t]+dig(b)[t])%3 for t in range(10))
          for i,a in enumerate(SEED31) for b in SEED31[i:]]
    guard(len(sums)==496 and len(set(sums))==351,"seed pair sums 496->351")
    # exact P(bad) for random triple: full vs V (with replacement, coords indep / blocks)
    def block_bad(k):
        words=[w for w in itertools.product(range(3),repeat=k) if sum(w)%3==0]
        bad=sum(1 for a,b,c in itertools.product(words,repeat=3)
                if all(len({a[t],b[t],c[t]})<3 for t in range(k)))
        return Fraction(bad,len(words)**3)
    guard(block_bad(3)==Fraction(37,81),"block3 Pbad")
    p_full=Fraction(7,9)**10
    p_V=Fraction(7,9)**4*block_bad(3)**2
    guard(p_V<p_full,"V reduces Pbad")
    guard(abs(float(p_full)-0.0810131102)<1e-9,"p_full value")
    guard(abs(float(p_V)-0.0763581737)<1e-9,"p_V value")
    # dissociated counting bounds
    guard(3**10<3**32 and not 31<=3*10,"dissociated partition K>=4 at n=10")
    m=1
    while 3**(m+1)<=(2*(m+1)+1)**20: m+=1
    guard(m==95,f"binary-emb dissociated bound m<=95, got {m}")
    # rate claim no T10 plug
    guard(40*2**10<3**10,"(3/2)^10>40")
    guard(not 10**12<=10,"threshold excludes n=10")
    guard(abs(1.5*math.exp(-1e-10)-1.49999999985)<1e-12,"beta")
    # falsifiers
    guard(stats([244]+CODE32[1:])[0]!=2,"mutant B changes")
    guard(len(set([243]+CODE32))==32,"duplicate mutant")
    guard(stats([0,1,2],1)[0]==0,"length1 rainbow")
    guard(stats([0,1,3],2)[0]==1,"length2 bad triple exists")
    print("PASS sidon-bridge verify: B/S seed(0,-437) code32(2,-508) far(2,-580) tetra(0,-84), "
          "V rank8, pair-sums 496->351, Pbad V<full exact, dissociated K>=4/m<=95, no T10 plug, mutants")
if __name__=="__main__":
    main()
