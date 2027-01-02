import itertools, math, numpy as np
from scipy.optimize import linprog
def frac_opt(pts):
    n=len(pts); E=list(itertools.combinations(range(n),2))
    w=[math.dist(pts[a],pts[b]) for a,b in E]
    A=[];bb=[]
    for r in range(1,n):
        for S in itertools.combinations(range(n),r):
            S=set(S); A.append([-(1 if ((a in S)!=(b in S)) else 0) for a,b in E]); bb.append(-1)
    res=linprog(w,A_ub=A,b_ub=bb,bounds=[(0,None)]*len(E),method='highs')
    return res.fun
def half_perim(pts):
    from scipy.spatial import ConvexHull
    h=ConvexHull(pts); return h.area/2  # in 2D .area is perimeter
tri=[(0,0),(1,0),(0.5,math.sqrt(3)/2)]
sq=[(0,0),(1,0),(1,1),(0,1)]
cen=tri+[(0.5,math.sqrt(3)/6)]
for name,P in [("triangle",tri),("square",sq),("triangle+centre",cen)]:
    print(name, round(frac_opt(P),6), round(half_perim(P),6))
rng=np.random.default_rng(1); worst=0
for _ in range(300):
    P=[tuple(x) for x in rng.random((6,2))]
    worst=max(worst, frac_opt(P)/half_perim(P))
    assert frac_opt(P) >= half_perim(P)-1e-9
print("random 6-point: LP/halfperimeter max ratio", round(worst,4))
