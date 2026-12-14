"""Independent exact arithmetic for the shifted trifference estimate."""
from fractions import Fraction as Q


def check(condition):
    if not condition:
        raise ArithmeticError("shift certificate failed")


def guards():
    bound = [2]
    for _ in range(12):
        bound.append(3 * bound[-1] // 2)
    for a in range(8):
        score = (Q(a, 2) - 4) * 2**a
        check(score >= max(-64, -4 - 10*a))
    for n, lo in ((11, 136), (12, 197)):
        lower = lo - bound[n-1]
        upper = bound[n] - 2*lower
        for m in range(lo, bound[n] + 1):
            square_sum = (lower + upper)*m - 3*lower*upper
            check(4*m*m + 10*n*square_sum < 8*(m*2**n - 3**n))
    for n, size in enumerate(bound[:11] + [135, 196]):
        check((n+2)*(size*Q(2, 3)**n)**2 < 32)
    for n in range(13, 30):
        m = Q(2)
        for _ in range(4):
            m = 1 + 8*Q(3, 4)**n*m*m
        check((n+2)*m*m < 32)
    for n in range(30, 42):
        loss = 4 + 3*n + n*(n-1) + n*(n-1)*(n-2)//6
        alpha = 2*(n*Q(5, 14)-4)*Q(28, 29)**n + (4*Q(3, 4)**n+2*Q(18, 29)**n)*loss
        beta = 2*(n*Q(3, 8)-4)*Q(29, 30)**n + 2*Q(29, 48)**n*loss
        check(alpha <= Q(83, 10) and beta <= Q(569, 100))
    check(32*Q(263, 10)**2 < 32*Q(2631, 100)**2)
    check(32*28**2 < 44*24**2)
    # The scalar constraints alone still admit size 94 at length ten.
    # This is no assertion that the code actually exists.
    check(bound[10] == 94 and 94 - 31 == bound[9])
    check(8*(94*2**10-3**10) <= 4*94**2 + 100*(31**2+31**2+32**2))
    check(13*(94*Q(2, 3)**10)**2 > 32)
    print("Shift guards passed. The scalar test alone stops before shift three.")


if __name__ == "__main__":
    guards()
