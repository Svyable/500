from itertools import product
# Units of 1/5. Test strict cuts, both bridge polarities and unrestricted signs.
def signs(n): return list(product([-1,1],repeat=n))
def good(P,s,B):
    return all(abs(s[i]*P[i][1]+s[i+1]*P[i+1][0])<=B for i in range(len(P)-1))
def dist(s,t):return sum(a!=b for a,b in zip(s,t))
for B in (10,11,12):
    D=[(a,b) for a in range(8) for b in range(8) if a*a+b*b<=50]
    for n in (1,2):
        worst=0; count=0
        for P in product(D,repeat=n):
            S=[s for s in signs(n) if good(P,s,B)]
            k=next((i for i in range(n) if P[i][0]+(P[i-1][1] if i else 5)<=B),n)
            for pol in (-1,1):
                J=[(s,t) for s,t in product(S,repeat=2) if any(abs(P[0][0]*s[0]+5*u)<=B and abs(P[0][0]*t[0]+pol*5*u)<=B for u in [-1,1])]
                assert J
                for s,t in product(S,repeat=2):
                    cost=min(dist(s,p)+dist(t,q) for p,q in J)
                    assert cost<=k
                    if k==n and s[0]!=pol*t[0]:assert cost==n
                    worst=max(worst,cost);count+=1
        print(B,n,count,worst)
