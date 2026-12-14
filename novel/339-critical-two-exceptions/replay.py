# SPDX-License-Identifier: Apache-2.0
from math import comb
from itertools import combinations

def check(p, msg):
    if not p: raise AssertionError(msg)

def masks(n,k):
    return [sum(1<<i for i in s) for s in combinations(range(n),k)]

cases=assignments=0
for k in range(1,6):
    for j in range(1,k+1):
        m=2*k-j
        P=(1<<(2*k))-1
        Q=((1<<m)-1)|(((1<<j)-1)<<(2*k))
        A={s for s in masks(2*k+j,k) if s&P==s}
        B={s for s in masks(2*k+j,k) if s&Q==s}
        I=A&B; J={P^s for s in I}; L={Q^s for s in I}
        check(not I&J and not I&L,(k,j,"separation"))
        R=B-(I|L)
        M=A|R
        p={s:P^s if s in A else Q^s for s in M}
        want=2*(comb(2*k,k)-comb(m,k))
        check(len(M)==len(set(p.values()))==want,(k,j,"matching"))
        X=(A-J)|(B-L); Y=I
        check(len(X)+len(Y)==want,(k,j,"cover size"))
        for s in A|B:
            for t in A|B:
                if not s&t and ((s in A and t in A) or (s in B and t in B)):
                    check(s in X or t in Y,(k,j,s,t,"cover"))
        cases+=1; assignments+=want
print(f"{cases} critical separation cases; {assignments} matched obligations PASS")
