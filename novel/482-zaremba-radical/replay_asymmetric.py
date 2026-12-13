"""Independent integer checks for the asymmetric joins and the scale change."""
from math import gcd


def check(ok, message):
    if not ok:
        raise ValueError(message)


def matrix(word):
    q, r, a, s = 1, 0, 0, 1
    for x in word:
        q, r, a, s = x*q+r, q, x*a+s, a
    return q, r, a, s


def euclid(a, q):
    digits = []
    while a:
        digit, rem = divmod(q, a)
        digits.append(digit)
        q, a = a, rem
    return digits


def certify(word, expected):
    q, r, a, s = matrix(word)
    check(q == expected, "denominator mismatch")
    check(abs(q*s-r*a) == 1 and 0 < a < q and gcd(q, a) == 1, "nonprimitive")
    check(min(word) > 0 and max(word) <= 5 and word[-1] >= 2, "illegal digit")
    check(euclid(a, q) == word, "noncanonical expansion")
    return q, r, a, s


def split(word):
    check(word[-1] >= 2, "cannot split a terminal one")
    return word[:-1] + [word[-1]-1, 1]


def check_state(A, B, C, q):
    _, r, _, _ = certify(A, q)
    _, R, b, _ = certify(B, 2*q)
    _, _, c, _ = certify(C, q)
    check(2*r+R == q and b+2*c == q, "broken link")
    for m in range(1, 6):
        certify(A+[m]+B[::-1], (2*m+1)*q*q)
    certify(split(A)+[5]+split(B)[::-1], 13*q*q)
    # Opposite terminal expansions let the two determinant terms cancel.
    L, H = C, split(C)
    if (len(B) - len(C)) % 2:
        L, H = H, L
    return (A+[1]+B[::-1], L+[5]+H[::-1],
            split(B)[:-1]+[2]+split(A)[:-1][::-1])


def check_substitutions():
    blocks = (([4], [4], [4]), ([5,1,3], [3,1,5], [4,2,2]),
              ([3,1,5,4], [4,2,2,4], [4,5,1,3]))
    states = [([], [], [])]
    count = 0
    for _ in range(5):
        more = []
        for a, b, c in states:
            words = [4]+a+[3], [5]+b+[5], [3]+c+[4]
            q = matrix(words[0])[0]
            for _ in range(3):
                words = check_state(*words, q)
                q = 3*q*q
                count += 1
            more.extend((x+a, y+b, z+c) for x, y, z in blocks)
        states = more
    print(f"{count} linked states, all six extractions passed")


def fibonacci(n):
    a, b = 0, 1
    for _ in range(n):
        a, b = b, a+b
    return a


def check_switch():
    for n in range(128):
        q = fibonacci(6*n+10)
        primary = [4,4]*n + [4,4,3]
        twice = [5] + [4,4]*n + [4,5]
        first = primary + [3] + twice
        P = [3,1,2,1]*n
        four = [1,1] + P + [3,1,2,1,2,4,4,1,2,1] + P + [4,2]
        final = first + [1] + four
        certify(primary, q)
        certify(twice, 2*q)
        Q, r, _, _ = certify(first, 7*q*q)
        _, _, a, _ = certify(four, 4*Q)
        check(4*r+a == 3*Q, "wrong second link")
        certify(final, 343*q**4)
        check(2 <= final[0] <= 4 and 2 <= final[-1] <= 4, "unstable")
        check(matrix(first + [2] + four)[0] != 343*q**4, "negative control")
    print("128 changes of scale passed, including the wrong-centre control")


if __name__ == "__main__":
    check_substitutions()
    check_switch()
