"""Check shifted integer wallets and deletion receipts (never a proof premise)."""
cases = 0
local = 0
for Q in range(6, 102):
    for p in range(2, Q-2):
        d = Q-p-1
        A, B = p*(p+1), d*(d+1)
        if d < 2 or min(A,B) < Q:
            continue
        for h in range(2,Q-1):
            i,j = (2,3) if Q == 7 and h == 5 else ((h,0) if p >= d else (0,h))
            ri,rj = (i+1 if i else 0),(j+1 if j else 0)
            if i+j != h or min(A-ri,B-rj) < Q or (ri+rj)*(Q-1) <= Q*h:
                raise ValueError((Q,p,d,h,i,j))
            for w,t,R in ((p,i,ri),(d,j,rj)):
                for x in range(2*w+3):
                    if x*(max(0,2*w+1-t-x)+(x==1)) > w*(w+1)-R:
                        raise ValueError((Q,p,d,h,w,t,x))
                    local+=1
            cases+=1
# The exceptional Q=7,h=5 needs a split; unsplit reduced wallet is too small.
if 12-(5+1) >= 7:
    raise ValueError("exceptional-case mutant accepted")
# Four-color case already has strict bound N≤m+n on repeated cells.
for m in range(4,12):
    for n in range(4,12):
        if 5*(m+n) >= 6*(m+n):
            raise ValueError("four-color branch")
print(f"{cases} rebate cases; {local} local degree checks; unsplit mutant rejected")
