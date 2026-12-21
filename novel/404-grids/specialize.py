"""Specialize the Lean proof. Only Lean and the kernel validate the resulting statements."""
from pathlib import Path
from math import gcd
import re

def specialize(P, Q, X, Y, Z):
    M = P*Q
    L = X*Y*Z
    assert 2 <= P < Q and gcd(P,Q)==1 and X >= 3 and X%2 and min(Y,Z)>1
    assert L%M==1 and gcd(X,Y*Z)==gcd(Y,Z)==1
    W = L*M
    I, J = pow(Q,-1,P), pow(P,-1,Q)
    A, B = Q*I, P*J
    AB = A+B
    C, D = (AB*L-1)//M, AB*L*L
    E, F, H, K = A*L*L, B*L*L, A*L, B*L
    XY, XZ, YZ = X*Y, X*Z, Y*Z
    TW, STEP = 2*YZ, (X-1)*YZ
    WX = W//X
    NP = NQ = 1
    def bez(a,b):
        u = pow(a,-1,b)
        return u,(1-a*u)//b
    u,V = bez(YZ,X)
    U = f'{u}+{-V*W//YZ*X}*G'
    c,d = bez(Z,XY)
    OMIT = f'{c}+{-d*W//Z*XY}*G,{d}'
    f,g = bez(Z,Y)
    BEZ = f'{f} ({g})'
    SUM = '+s'*M
    ITER = '(h _).mpr ('*M+'x'+')'*M
    steps=[]
    for j in reversed(range(1,(X-1)//2)):
        steps.append(f"""have e{j} := even (n+{TW*j}*R G) (by
        rw [show n+{TW*j}*R G+{XZ}*R G=n+{XZ}*R G+({YZ}*R G)*{2*j} by omega,
          show n+{TW*j}*R G=n+({YZ}*R G)*{2*j} by omega, walk pa, walk pa]
        exact e)
      rw [show n+{TW*(j+1)}*R G=n+{TW*j}*R G+{TW}*R G by omega,e{j}]""")
    REPEAT = '\n      '.join(steps+['exact even n e'])
    env = locals()
    proof = Path('Grid.lean.in').read_text()
    proof = re.sub(r'@([A-Z]+)@',lambda t:str(env[t[1]]),proof)
    Path(f'Grid{M}.lean').write_text(proof)

specialize(2,5,3,7,11)
specialize(2,7,3,5,29)
specialize(3,5,7,11,23)
