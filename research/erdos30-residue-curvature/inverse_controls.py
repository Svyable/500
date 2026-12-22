from itertools import combinations
count = 0
for m in range(1,12):
    for k in range(1,m+1):
        for A in combinations(range(m),k):
            ds=[b-a for a,b in combinations(A,2)]
            if len(ds)!=len(set(ds)): continue
            for W in range(2,13):
                for q in range(2,W+1):
                    if W%q: continue
                    F=lambda r,t:sum(max(0,W-(t-a)) for a in A if a%q==r and t>=a)
                    g=lambda r,t:F(r,t)-2*F(r,t-1)+F(r,t-2)
                    for r in range(q):
                        times=range(-2,m+W+2)
                        decoded=[t for t in times if t%q==r and g(r,t)==W]
                        if decoded!=[a for a in A if a%q==r]: raise ValueError("decode")
                        for t in times:
                            z=g(r,t)
                            if t%q==r:
                                if z not in (0,W): raise ValueError("binary")
                            elif (t-1)%q==r:
                                if W*z!=-(W+1)*g(r,t-1)+g(r,t-W-1): raise ValueError("expiry")
                            elif z: raise ValueError("support")
                    # centered difference energy, integer scaling qW
                    C=[sum(b-a==d for a,b in combinations(A,2)) for d in range(1,W+1)]
                    U=lambda r,t:q*F(r,t)-sum(F(j,t) for j in range(q))
                    E=sum((U(r,t)-U(r,t-1))**2 for r in range(q) for t in range(-2,m+W+2))
                    rhs=q*(q-1)*W*(W+1)*k-2*q*sum(d*(q*(d%q==0)-1)*C[d-1] for d in range(1,W+1))
                    if E!=rhs: raise ValueError("energy identity")
                    S=sum(U(r,t)**2 for r in range(q) for t in range(-2,m+W+2))
                    if 4*S<q*(q-1)*W*(W+1)*k-(q-1)*W*W-q*(q-1)*W: raise ValueError("separation")
                    count+=1
print(f"{count:,} exact nonempty Sidon instances: inverse and energy controls passed")
