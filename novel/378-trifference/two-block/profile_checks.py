"""Independent small-box regression checks. No solver output is imported by Lean."""
from profiles import H, check, combinations, product, solve

def direct(m,n):
    words = list(product(range(m),range(n),H))
    ban = [[0]*len(words) for _ in words]
    for i,j,k in combinations(range(len(words)),3):
        if all(len(s)<3 for s in map(set,zip(words[i],words[j],words[k]))):
            ban[i][j] |= 1<<k
    best = 0
    def visit(selected,mask):
        nonlocal best
        best=max(best,len(selected))
        while len(selected)+mask.bit_count()>best:
            b=mask&-mask
            j=b.bit_length()-1
            mask ^= b
            nxt=mask
            for i in selected:
                nxt &= ~ban[i][j]
            visit(selected+[j],nxt)
    visit([], (1<<len(words))-1)
    return best

if __name__=='__main__':
    for m,n in [(0,5),(1,1),(1,2),(1,4),(2,2),(2,3),(2,4),(3,3),(3,4),(4,4)]:
        w=solve(m,n)
        check(m,n,w)
        v=direct(m,n)
        assert len(w)==v,(m,n,len(w),v)
        print(m,n,v)
