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
for trial in range(10000):
    n=rng.randrange(3,7); m=rng.randrange(2,8)
    edges=[[(rng.randrange(n),rng.randrange(n),rng.randrange(5)) for _ in range(rng.randrange(1,9))] for _ in range(m)]
    M=max(2,*[2*sum(w for a,b,w in row) for row in edges])
    x=[rng.randrange(-8,9) for _ in range(n-1)]; x.append(-sum(x))
    y=x[:]; D=M**(2*m); paid=frozen=0
    for t,row in enumerate(edges):
        et=q(row,y); L=lap(row,y); z=[M*v-l for v,l in zip(y,L)]
        require(sq(L)<=M*et and et<=M*sq(y),"static caps")
        require(sq(z)==M*M*sq(y)-2*M*et+sq(L),"exact loss")
        require(sum(z)==0,"mean preservation")
        paid+=et*M**(2*(m-t)); frozen+=q(row,x); y=z
    C=2+m*(m-1)
    require(frozen*D<=C*paid,"frozen block tariff")
    require(paid<=M*(D*sq(x)-sq(y)),"block loss")
# Actual alternating path, scaled by 4 after two half steps.
for a in range(-20,21):
    for b in range(-20,21):
        x=[a,b,-a-b]
        y=x[:]
        for row in [[(0,1,1)],[(1,2,1)]]:
            y=[2*v-l for v,l in zip(y,lap(row,y))]
        require(sq(y)<=4*sq(x),"sharp fourfold contraction")
        if a==b: require(sq(y)==4*sq(x),"attainment")
require(q([(0,1,1)],[1,1,-2])==0,"instantaneous first gap zero")
require(q([(1,2,1)],[-2,1,1])==0,"instantaneous second gap zero")
print("PASS 10000 weighted switching controls and 1681 alternating-path controls")
