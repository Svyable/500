"""Rational certificates for the restricted K5 interval in Interval.md."""
from fractions import Fraction as Q
from math import comb

# Recovered by the 512-block recount in Svyable/500 PR 147.
F = (73014444032, -45885685760, 36993761280, -6459228160,
     6585057280, -2013265920, 335544320)
B = Q("0.0016487776643")
W = Q("0.001648779434292")


def require(condition, detail):
    if not condition:
        raise ValueError(detail)


def certify(poly, left=Q(0), right=Q(1, 2), depth=0):
    """Prove poly >= 0 by clearing (1+u)^degree on t=(l+ru)/(1+u)."""
    n = len(poly)-1
    coeff = [Q(0)]*(n+1)
    for k, c in enumerate(poly):
        for j in range(k+1):
            value = c*comb(k,j)*left**(k-j)*right**j
            for i in range(n-k+1):
                coeff[j+i] += value*comb(n-k,i)
    if min(coeff) >= 0:
        return 1, depth
    require(depth < 40, ('unresolved', left, right))
    mid = (left+right)/2
    a, d = certify(poly, left, mid, depth+1)
    b, e = certify(poly, mid, right, depth+1)
    return a+b, max(d,e)


def add(*terms):
    return [sum(t[i] for t in terms if len(t) > i)
            for i in range(max(map(len, terms)))]


def mul(*terms):
    result = [1]
    for term in terms:
        if isinstance(term, (int, Q)):
            term = [term]
        c = [0]*(len(term)+len(result)-1)
        for i,a in enumerate(result):
            for j,b in enumerate(term):
                c[i+j] += a*b
        result = c
    return result


def check(name, poly, left, right):
    count, depth = certify(poly, left, right)
    print(name, 'certified on', count, 'intervals with depth', depth)


def main():
    p = Q(2959103, 4522860)
    witness = sum(c*p**i for i,c in enumerate(F))/512**5
    require(witness == Q(1479930580034159311782759689592341997779299,
                        897591605798862997810880929895110252953600000), 'witness')
    require(B <= witness < W and W-B < Q('1.77e-9'), 'interval')
    base = [(-1)**i * sum(comb(k,i)*F[k] for k in range(i,len(F)))
            for i in range(len(F))]
    base[0] -= B*512**5
    A, T = [80,0,32], [0,1]
    U = add(A,[48])
    L, R = Q(8,25), Q(9,25)
    C = 120*2048*2**5

    # The fallback is (64-32t^2)(2-1/t).
    fallback = add(base, mul(C,[64,0,-32],T,T,T,[-1,2]))
    check('fallback left', fallback, Q(0), L)
    check('fallback right', fallback, R, Q(1,2))

    # 16 t^2 f_0(h/4) = 16 t^2 f_1(h/4).
    def corner(delta):
        return add(U,mul(-4,T,add(mul(4,A),delta)),
                   mul(16,T,T,add(mul(2,A),delta)))

    # For t in [8/25,9/25] both minima occur at h/4.
    delta = [347,-948]
    check('middle derivative', add(A,[176],mul(-2,T,add(mul(4,A),delta))), L,R)
    check('middle corner', add(mul(16,base),mul(C,T,T,corner(delta))), L,R)
    check('middle free', add(mul(8,A,base),mul(-C,T,T,T,T,delta,delta)), L,R)

    # For h <= 2.73 use delta = 0.
    L, R = Q(100,273), Q(1,2)
    check('exact corner', corner([0]), L,R)
    # For h in [2.7,2.73] f_1 increases from h/4 onwards.
    M = Q(10,27)
    check('exact derivative', add(A,[176],mul(-8,T,A)), L,M)
    # For h in [2,2.7] certify f_1 on the full line by the discriminant.
    q = add([64],mul(-4,T,A))
    check('exact discriminant', add(mul(4,U,add(mul(2,T,T,A),[-16])),
                                    mul(-1,q,q)), M,R)
    print('Restricted interval verified:', B, W)


if __name__ == '__main__':
    main()
