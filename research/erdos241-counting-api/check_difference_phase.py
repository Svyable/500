"""Exact controls for B3 endpoint-complement phase reconstruction."""
from itertools import combinations_with_replacement

def need(p,msg):
    if not p:
        raise RuntimeError(msg)

def br(A,r):
    sums=set()
    for t in combinations_with_replacement(A,r):
        s=sum(t)
        if s in sums:
            return False
        sums.add(s)
    return True

def dif(A):
    return {x-y for x in A for y in A if x>y}

def reflect(A,D):
    return {D-x for x in A}

count=seeds=intervals=0
for D in range(25):
    A=[0] if D==0 else [0,D]
    def rec(lo):
        global count,seeds,intervals
        if not br(A,3):
            return
        count+=1
        P=dif(A)
        C={d for d in P if D-d in P}
        I=set(A)-{0,D}
        R=reflect(I,D)
        need(C==I|R,"candidate exactness")
        need(not I&R,"fixed or overlapping orientation")
        need(all(abs(a-b) not in P for a in I for b in R),"cross glare")
        for seed in C:
            J={d for d in C if d==seed or abs(d-seed) in P}|{0,D}
            need(J in (set(A),reflect(A,D)),"seed decoder")
            need(dif(J)==P and br(sorted(J),3),"actual realization")
            seeds+=1
        need(dif([x+127 for x in A])==P,"translation invariance")
        total=0
        for a in A:
            for b in A:
                if b>=a: continue
                C0={p for p in P if a-b-p in P}
                I0={c for c in A if b<c<a}
                left={c-b for c in I0}; right={a-c for c in I0}
                need(not left&right and C0==left|right,"actual interval rank")
                total+=len(C0); intervals+=1
        k=len(A)
        need(total==k*(k-1)*(k-2)//3,"summed ordered triple identity")
        for x in range(lo,D):
            A.append(x)
            rec(x+1)
            A.pop()
    rec(1)
need((count,seeds)==(1097,3804),"test population changed")

# Classical Bloom pair, B2 but not B3, no common normalized orientation.
A=[0,1,4,10,12,17]
B=[0,1,8,11,13,17]
need(br(A,2) and br(B,2) and not br(A,3) and not br(B,3),"B2/B3 boundary")
P=dif(A)
need(P==dif(B) and len(P)==15 and set(A)!=set(B) and set(A)!=reflect(B,17),"homometric pair")
C={d for d in P if 17-d in P}
need(any(abs(x-y) in P for x in set(A)-{0,17} for y in reflect(set(A)-{0,17},17)),"dropped B3 cross condition")
need(C!=(set(A)|reflect(A,17))-{0,17},"dropped B3 candidate")
need(dif([])==dif([0]),"empty/singleton boundary")
print("phase exact controls",count,"B3 rulers;",seeds,"interior seeds;",intervals,"interval ranks; Bloom and boundary controls PASS")
