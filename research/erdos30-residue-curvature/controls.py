from itertools import combinations
from fractions import Fraction

def require(b, details):
    if not b:
        raise RuntimeError(details)

modes = 0
for q in range(1, 8):
    for E in range(1, 15):
        for H in range(15):
            for B in range(15):
                if E > H+B:
                    continue
                a = min(E, B)
                modes += 1
                atoms = [([Fraction(1,q)]*q, Fraction(E-a,E))]
                atoms += [([int(i==r) for i in range(q)], Fraction(a,q*E))
                          for r in range(q)]
                for values,w in atoms:
                    require(sum(values)==1 and w>=0, (q,E,H,B,values,w))
                require(sum(w for _,w in atoms)==1, atoms)
                require(all(sum(w*v[i] for v,w in atoms)==Fraction(1,q)
                            for i in range(q)), atoms)
                M = [[E*sum(w*v[r]*v[s] for v,w in atoms) for s in range(q)]
                     for r in range(q)]
                require(sum(M[i][i] for i in range(q))<=Fraction(H,q)+B, M)
                require(all(sum(row)==Fraction(E,q) for row in M), M)
                require(all(M[r][s]==Fraction(E-a+q*a*int(r==s),q*q)
                            for r in range(q) for s in range(q)), M)
                require(all(M[r][s]<=Fraction(H,q)
                            for r in range(q) for s in range(q) if r!=s), M)

def field(A, H, t):
    return sum(H-(t-x) for x in A if 0<=t-x<H)
def curvature(A, H, t):
    return field(A,H,t)-2*field(A,H,t-1)+field(A,H,t-2)

checks = 0
for k in range(5):
    for A in combinations(range(-3,7),k):
        for q in range(1,6):
            for H in range(q,13,q):
                for r in range(q):
                    B = [a for a in A if a%q==r]
                    for t in range(-3,20):
                        x=curvature(B,H,t)
                        y=H*B.count(t)-(H+1)*B.count(t-1)+B.count(t-H-1)
                        require(x==y,(B,H,t,x,y))
                        if t%q!=r and (t-1)%q!=r:
                            require(x==0,(B,H,t))
                        checks+=1
require(curvature([0],3,0)==3, 'ghost control')

energy_checks = 0
for k in range(6):
    for A in combinations(range(-6,10),k):
        for q in range(2,7):
            for H in range(q,19,q):
                for r in range(q):
                    B=[a for a in A if a%q==r]
                    e=sum(curvature(B,H,a)**2 for a in B)
                    require(e==H*H*len(B),(B,H,q,r,e))
                    # repeated marks: energy with multiplicity >= H^2 per mark
                    C=B+B[:1]
                    e2=sum(curvature(C,H,a)**2 for a in C)
                    require(e2>=H*H*len(C),(C,H,q,r,e2))
                    energy_checks+=1
# falsifiers: q=1 boundary and a corrupted energy identity must fail
require(curvature([0,1],3,1)!=3*[0,1].count(1),'q=1 boundary')
require(sum(curvature([0],3,a)**2 for a in [0])!=2*2*1,'corrupt H rejected')

def l2_list(u):
    return sum(x*x for x in u)

def diffs_list(u):
    prev=0
    out=[]
    for x in u:
        out.append(x-prev)
        prev=x
    out.append(0-prev)
    return out

def delta2_energy(u):
    return l2_list(diffs_list(diffs_list(u)))

poincare_checks = 0
for n in range(0, 9):
    for u in combinations(range(-2, 3), n):
        # combinations are strictly increasing; also test signed windows
        seq=list(u)
        require(delta2_energy(seq) <= 16 * l2_list(seq), seq)
        poincare_checks += 1
for n in range(1, 8):
    for mask in range(3**n):
        seq=[]
        x=mask
        for _ in range(n):
            seq.append((x%3)-1)
            x//=3
        require(delta2_energy(seq) <= 16 * l2_list(seq), seq)
        poincare_checks += 1

nyquist=[1 if i%2==0 else -1 for i in range(13)]
require(l2_list(nyquist)==13, 'nyquist energy')
require(delta2_energy(nyquist)==196, 'nyquist curvature')
require(delta2_energy(nyquist) <= 16*13, 'constant 16 holds')
require(not (delta2_energy(nyquist) <= 15*13), 'constant 15 rejected')
require(delta2_energy([1])==6, 'impulse curvature')

def ramp_energy(H):
    return sum(k*k for k in range(1,H+1))
def ramp_curv_energy(H):
    return H*H+(H+1)*(H+1)+1

ramp_checks=0
for H in range(1, 41):
    require(6*ramp_energy(H)==H*(H+1)*(2*H+1), H)
    require(H*ramp_curv_energy(H) < 16*ramp_energy(H), H)
    # Poincare lower bound (1/16) curv is strictly below field energy
    require(ramp_curv_energy(H) < 16*ramp_energy(H), H)
    ramp_checks += 1
require(ramp_energy(12)==650 and ramp_curv_energy(12)==314, 'H=12 ramp')

def is_prime(n):
    if n<2: return False
    d=2
    while d*d<=n:
        if n%d==0: return False
        d+=1
    return True

def singer(p):
    def mul(u,v,modpoly):
        res=[0]*5
        for i in range(3):
            for j in range(3):
                res[i+j]=(res[i+j]+u[i]*v[j])%p
        for k in range(4,2,-1):
            if res[k]:
                coef=res[k]; res[k]=0
                A,B,C=modpoly
                res[k-1]=(res[k-1]-coef*A)%p
                res[k-2]=(res[k-2]-coef*B)%p
                res[k-3]=(res[k-3]-coef*C)%p
        return res[:3]
    def factors(n):
        f=[]; d=2; x=n
        while d*d<=x:
            if x%d==0:
                f.append(d)
                while x%d==0: x//=d
            d+=1
        if x>1: f.append(x)
        return f
    order=p**3-1
    fac=factors(order)
    for A in range(p):
        for B in range(p):
            for C in range(1,p):
                if any((x*x*x + A*x*x + B*x + C)%p==0 for x in range(p)):
                    continue
                modpoly=(A,B,C)
                g=[0,1,0]
                def powg(e):
                    base=g[:]; res=[1,0,0]
                    while e:
                        if e&1: res=mul(res,base,modpoly)
                        base=mul(base,base,modpoly)
                        e>>=1
                    return res
                if any(powg(order//q)==[1,0,0] for q in fac):
                    continue
                def frob(u,k):
                    r=u[:]
                    for _ in range(k):
                        acc=[1,0,0]; base=r[:]; e=p
                        while e:
                            if e&1: acc=mul(acc,base,modpoly)
                            base=mul(base,base,modpoly)
                            e>>=1
                        r=acc
                    return r
                D=[]; theta=[1,0,0]; N=p*p+p+1
                for i in range(N):
                    t1=frob(theta,1); t2=frob(theta,2)
                    sm=[(theta[j]+t1[j]+t2[j])%p for j in range(3)]
                    if sm==[0,0,0]:
                        D.append(i)
                    theta=mul(theta,g,modpoly)
                return D
    raise RuntimeError('singer')

def ruzsa(p):
    return [2*p*k + (k*k % p) for k in range(p)]

def is_sidon(A):
    diffs=set()
    A=list(A)
    for i in range(len(A)):
        for j in range(i+1,len(A)):
            d=abs(A[i]-A[j])
            if d in diffs: return False
            diffs.add(d)
    return True

def window_values(f, t0, n):
    return [f(t0+i) for i in range(n)]

def profile_transfer(A, H, q):
    A=sorted(A)
    t0=min(A)-2
    n=(max(A)+H+2)-t0
    F=lambda t: field(A,H,t)
    devE=0
    startE=0
    fullC=0
    for r in range(q):
        def Fr(t, r=r):
            return field([a for a in A if a%q==r], H, t)
        def dv(t, r=r):
            return q*Fr(t)-F(t)
        win=window_values(dv, t0, n)
        e=l2_list(win)
        c=delta2_energy(win)
        require(c <= 16*e, (A,H,q,r,c,e))
        devE += e
        fullC += c
        for a in A:
            if a%q==r:
                curv=dv(a)-2*dv(a-1)+dv(a-2)
                startE += curv*curv
                require(H*(q-1)-1 <= curv, (A,H,q,r,a,curv))
    require(startE <= fullC, (A,H,q,startE,fullC))
    require(startE <= 16*devE, (A,H,q,startE,devE))
    # genuine but lossy: (1/16) H^2 |A| is far below q-scaled deviation energy
    # once the ramp is wider than a few units
    return devE, startE, fullC

sidon_checks=0
profiles=[]
for p in (3,5,7):
    D=singer(p)
    require(is_sidon(D) and len(D)==p+1, D)
    profiles.append(D)
for p in (5,7,11):
    A=ruzsa(p)
    require(is_sidon(A) and len(A)==p, A)
    profiles.append(A)

scaling_rows=[]
for A in profiles:
    for q in (2,3):
        for H in range(q, 25, q):
            if H> max(A)-min(A)+1 and H>12:
                continue
            devE, startE, fullC = profile_transfer(A,H,q)
            # unscaled deviation energy is devE / q^2
            require(devE >= Fraction(H*H*len(A), 16), (A,H,q,devE))
            sidon_checks += 1
            if H in (q, 12 if 12%q==0 else 2*q):
                scaling_rows.append((len(A), H, q, devE, startE))

# factor-H loss on Singer/Ruzsa: actual deviation grows faster than the
# start-curvature Poincare lower bound.
loss_checks=0
for A in profiles:
    q=3
    ratios=[]
    for H in (3,6,12,24):
        if H > max(A)-min(A)+H:  # always true; keep widths that fit modest windows
            pass
        devE, startE, fullC = profile_transfer(A,H,q)
        # compare unscaled: Poincare LB = startE/(16 q^2), deviation = devE/q^2
        # ratio actual/LB = devE / (startE/16) = 16 devE / startE
        require(startE>0, (A,H))
        ratios.append(Fraction(16*devE, startE))
        loss_checks += 1
    require(ratios[-1] > ratios[0], (A, ratios))
    require(ratios[-1] > 4*ratios[0] or ratios[-1] > 40, (A, ratios))

# one-mark H=12 q=3 numbers matching Lean
A=[0]; H=12; q=3
devE, startE, fullC = profile_transfer(A,H,q)
require(devE==2600+650+650, devE)
require(startE==576, startE)
require(12*startE < 16*2600, 'one-mark H loss')

print(f'{modes} nonnegative lift parameter cases; {checks} exact residue-curvature checks; '
      f'{energy_checks} exact curvature-energy checks; {poincare_checks} discrete Poincare checks; '
      f'{ramp_checks} ramp scaling checks; {sidon_checks} Singer/Ruzsa transfer checks; '
      f'{loss_checks} factor-H loss checks')
