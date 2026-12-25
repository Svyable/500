"""Independent exact integer controls; no numerical tolerance or Lean dependency."""
from random import Random
rng = Random(123456789)
def sq(x): return sum(v*v for v in x)
def q(edges, x): return sum(w*(x[a]-x[b])**2 for a,b,w in edges)
def lap(edges,x):
    out=[0]*len(x)
    for a,b,w in edges:
        g=w*(x[a]-x[b])
        out[a]+=g
        out[b]-=g
    return out
def require(ok, msg):
    if not ok: raise AssertionError(msg)
def cross(e,f):
    a,b,_=e; c,d,_=f
    return int(a==c)-int(a==d)-int(b==c)+int(b==d)
def overlap(rows):
    return sum(e[2]*f[2]*cross(e,f)**2 for t,row in enumerate(rows) for r in range(t)
        for e in row for f in rows[r])
tight=0
for trial in range(10000):
    n=rng.randrange(3,7); m=rng.randrange(2,8)
    edges=[[(rng.randrange(n),rng.randrange(n),rng.randrange(5)) for _ in range(rng.randrange(1,9))] for _ in range(m)]
    M=max(2,*[2*sum(w for a,b,w in row) for row in edges])
    x=[rng.randrange(-8,9) for _ in range(n-1)]; x.append(-sum(x))
    y=x[:]; D=M**(2*m); paid=frozen=0
    for t,row in enumerate(edges):
        et=q(row,y); L=lap(row,y); z=[M*v-l for v,l in zip(y,L)]
        paid+=et*M**(2*(m-t)); frozen+=q(row,x); y=z
    O=overlap(edges)
    require(frozen*D*M*M <= (2*M*M+2*O)*paid,"overlap tariff")
    if O < M*M*m*(m-1)//2: tight+=1
require(overlap([[(0,1,1)],[(1,2,1)]])==1,"three-path overlap")
require(overlap([[(0,1,1),(2,3,1),(4,5,1)]]*2+[[(1,2,1),(3,4,1)]])==20,"matching overlap")
print(f"PASS 10000 exact overlap controls; {tight} better than total-weight tariff; both opposing sharp-spectral tariff examples")
