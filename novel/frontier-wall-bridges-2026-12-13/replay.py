#!/usr/bin/env python3
"""Independent exact finite checks. Not a proof of the analytic apex."""
from fractions import Fraction as Q
from math import gcd, lcm

def need(b, msg):
    if not b:
        raise ValueError(msg)

for seed in (20, 23):
    b = seed
    for n in range(8, 39):
        if n > 8:
            b = 3*b//2
        need(n*(b*2**n)**2 < 32*3**(2*n), "trifference gap")
print("PASS shortening, 31 lengths, two seed bounds")

types = [(0,1,2),(1,0,2),(1,1,3),(2,1,4),(1,2,4),(2,2,5),(2,3,6)]
N = 100
cost = [[0 if x == y == 0 else 9999 for y in range(N+1)] for x in range(N+1)]
for x in range(N+1):
    for y in range(N+1):
        for a,b,v in types:
            if x >= a and y >= b:
                cost[x][y] = min(cost[x][y],cost[x-a][y-b]+v)
        need(cost[x][y] == max(2*x,2*y,(3*x+2*y+1)//2), ("pareto",x,y))
print("PASS Pareto DP", (N+1)**2)

def mob(n):
    out,p=1,2
    while p*p<=n:
        if n%p==0:
            n//=p
            out=-out
            if n%p==0:
                return 0
        p+=1
    return -out if n>1 else out

def phi(n):
    return sum(gcd(i,n)==1 for i in range(1,n+1))

phis=[0]+[phi(n) for n in range(1,41)]
mus=[0]+[mob(n) for n in range(1,41)]
count=0
for z in range(1,41):
    G=sum(Q(mus[r]**2,phis[r]) for r in range(1,z+1))
    H=sum(Q(1,r) for r in range(1,z+1))
    need(G>=H,"radical majorant")
    y=[Q(0)]+[Q(mus[r],phis[r])/G for r in range(1,z+1)]
    lam=[Q(0)]+[d*sum(mus[k]*y[d*k] for k in range(1,z//d+1)) for d in range(1,z+1)]
    need(lam[1]==1 and all(abs(a)<=1 for a in lam),"weights")
    for r in range(1,z+1):
        need(sum(lam[d]/d for d in range(r,z+1,r))==y[r],"inversion")
    need(sum(lam[d]*lam[e]/lcm(d,e) for d in range(1,z+1) for e in range(1,z+1))==1/G,"quadratic")
    primes=[p for p in range(2,z+1) if phis[p]==p-1]
    for a in [0,1,7,29,100,1811]:
        for h in [1,7,20,80,200]:
            sift=sum(all(m%p for p in primes) for m in range(a+1,a+h+1))
            need(sift<=h/G+z*z,"sieve")
            pack=[]
            for m in range(a+h,a,-1):
                if all(gcd(m,v)==1 for v in pack):
                    pack.append(m)
            need(len(pack)<=h/G+z*z+len(primes),"pack")
            count+=1
print("PASS exact Selberg replay",count,"intervals")

ct=0
for j in range(1,31):
    for k in range(101):
        c=Q(k,100)
        t=1-c*c
        need(t*(c*c)**j<=Q(1,j+1),"bad semicircle")
        ct+=1
for a in range(1,33):
    for b in range(1,33):
        u=Q(a,b)
        if Q(1,4)<=u<=4:
            need(4*u/(1+u)**2>=Q(16,25),"near radius concentration")
print("PASS order-zero scalar inequalities",ct,"half-circle controls")
