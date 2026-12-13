"""Independent Euclidean tests for the third step. No Lean tables are read."""

from math import gcd

from replay_asymmetric import check, euclid, fibonacci, matrix


def legal(d, b):
    return 0 < b < d and gcd(d, b) == 1 and max(euclid(b, d)) <= 5


def inputs(n):
    # Reconstruct the two convergents by the signed corrections, without
    # using the auxiliary digits or any of the obstruction certificates.
    q = fibonacci(6*n + 10)
    a = fibonacci(6*n + 7)
    check(legal(q, a), "input")
    q, a = 7*q*q, 7*q*a - 2
    check(legal(q, a), "first fold")
    q, a = 7*q*q, 7*q*a - 4
    check(legal(q, a), "second fold")
    Q, r, b, t = matrix(euclid(a, q))
    check((Q, b, Q*t-a*r) == (q, a, 1), "orientation")
    return q, a, r


def main():
    tested = 0
    for n in range(12):
        q, a, r = inputs(n)
        for b in (a, r):
            for p in range(1, 38):
                limit = 217 if p == 7 else 37
                for offset in range(-limit, limit+1):
                    ok = legal(p*q*q, p*q*b+offset)
                    check(ok == (p <= 6 and abs(offset) == 1),
                          f"index {n}, p={p}, sign and offset {offset}")
                    tested += 1
    q, a, r = inputs(0)
    check(legal(5*q*q, 5*q*r+38), "sharpness at 38")
    check(legal(7*q*q, 7*q*a+218), "sharpness at 218")
    check(not legal(7*q*q, 7*q*a-218), "wrong sign at 218")
    for n, offset in enumerate((218, 19655, 13011802)):
        q, a, _ = inputs(n)
        check(legal(7*q*q, 7*q*a+offset), f"third step for input {n}")
    print(f"{tested} window checks, three third steps, sharpness and wrong-sign controls passed")


if __name__ == "__main__":
    main()
