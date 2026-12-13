"""Replay the cyclic candidates and certify the final four obstructions.
No SAT solver; exact finite integer checks; guards survive python -O.
"""
from collections import Counter, defaultdict
from itertools import combinations, product
from cyclic_lift import families, moment, graph, opts, solve

CERTS = {
    (11, 101): ((11, 22, 281), (2, 8)),
    (13, 83): ((13, 26, 83), (2, 6)),
    (19, 43): ((19, 38, 533), (5, 9)),
    (25, 53): ((25, 50, 106), (0, 6)),
}
ROWS = {
    (11, 101): [1023,449,131,518,269,794,180,40,720,864],
    (13, 83): [1023,417,674,5,523,406,332,152,592,864],
    (19, 43): [1023,17,195,390,780,681,290,660,344,608],
    (25, 53): [1023,137,298,676,273,707,390,788,600,96],
}

def guard(ok, msg):
    if not ok: raise SystemExit(msg)

def singleton(a,b,c):
    return (a&~(b|c))|(b&~(a|c))|(c&~(a|b))

def kernel(rows, n):
    return [x for x in range(1<<n) if all((x&r).bit_count()%2==0 for r in rows)]

def certify(F):
    C=Counter(F)
    guard(len(C)==20 and set(C.values())=={2}, 'not a doubled family')
    # Preserve weight grouping and numeric order (as in the orbit enumeration).
    A=sorted(C,key=lambda a:(a.bit_count(),a))
    key=(A[0],A[10]); guard(key in CERTS,'unexpected survivor')
    for i in range(10):
        light=[a for a in A if not a&(1<<i)]
        forced=[a for a in light if any((b&~a)==1<<i for b in A)]
        free=[a for a in light if a not in forced]
        guard(len(light)==13 and len(forced)==3 and len(free)==10,'column sizes')
        # Equal-copy indicators have parity zero: 13 light supports and 13
        # light-1 words, likewise 5 supports and 5 light-1 words in each slice.
        slices=[light]+[[a for a in light if a&(1<<j)] for j in range(10) if j!=i]
        guard([len(s) for s in slices]==[13]+[5]*9,'slice sizes')
        rows=[sum(1<<k for k,a in enumerate(free) if a in s) for s in slices]
        if i==0: guard(rows==ROWS[key],'pinned row mismatch')
        guard(kernel(rows,10)==[0],'parity kernel is nontrivial')
        # Tightness control: any missing parity row permits a nonzero vector.
        guard(all(len(kernel(rows[:j]+rows[j+1:],10))==2 for j in range(10)), 'rank control')
    t,(i,j)=CERTS[key]
    guard(len(set(t))==3 and all(a in C for a in t),'bad triple')
    guard(singleton(*t)==(1<<i)|(1<<j),'not exactly two singleton coordinates')
    hi=next(a for a in t if a&(1<<i)); hj=next(a for a in t if a&(1<<j))
    guard(hi!=hj,'same heavy owner')
    # Exhaust all local orientations of the complementary light pairs at
    # the two coordinates. A triple of copies misses both rainbows each time.
    li=[a for a in t if a!=hi]; lj=[a for a in t if a!=hj]
    for p in product((0,1),repeat=4):
        def fails(copies):
            d=dict(zip(t,copies))
            return ((p[0]^d[li[0]])==(p[1]^d[li[1]]) and
                    (p[2]^d[lj[0]])==(p[3]^d[lj[1]]))
        guard(any(fails(c) for c in product((0,1),repeat=3)),'orientation escapes')
    print(key,'10 trivial kernels; forbidden support triple',t,'coordinates',i,j)
    return key

def main():
    A=defaultdict(list)
    for F in families(3):A[moment(F)].append(F)
    counts=[0]*5; found=set()
    for B in families(4):
        for F3 in A.get(tuple(4-x for x in moment(B)),[]):
            F=F3+B;counts[0]+=1;G=graph(F)
            if G is None:continue
            counts[1]+=1;O=opts(F,G,0)
            if O is None:continue
            counts[2]+=1
            if not O:continue
            counts[3]+=1;choices={i:opts(F,G,i) for i in range(10)}
            if all(choices.values()) and solve(choices):
                counts[4]+=1;found.add(certify(F))
    guard(counts==[191,64,40,12,4],'cyclic replay mismatch')
    guard(found==set(CERTS),'missing or extra survivor')
    print('PASS',counts+[0],'; all 4 doubled families excluded')

if __name__=='__main__':main()
