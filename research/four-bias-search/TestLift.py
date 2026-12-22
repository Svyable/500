"""Recover composed NAE. Deliberately break one coefficient and the support budget."""

from General import reconstruct, U, S, sets


def nae(x):
    return int(len(set(x)) > 1)


def f(s):
    return nae([nae([int(3 * i + j in s) for j in range(3)]) for i in range(3)])


def test():
    a = dict.fromkeys(S(2), 0)
    t = {s: f(s) for s in S(3)}
    q = {
        s: sum((-1) ** (k + 1) * sum(f(d) for d in sets(s, k)) for k in range(5))
        for s in S(4)
    }

    def recover(N):
        return reconstruct(a, a, t, t, [0] * 9, q, N)

    c = recover(27)
    for k in range(10):
        for s in S(k):
            if sum(x for d, x in c.items() if set(d) <= set(s)) != f(s):
                raise AssertionError(s)
    for N in [26, 27]:
        if N == 27:
            q[0, 1, 3, 4] = 0
        try:
            recover(N)
        except ValueError as exc:
            if str(exc) != "Invalid reconstruction":
                raise
        else:
            raise AssertionError("Bad witness survived")
    print("512 values agree. Both invalid inputs rejected.")


if __name__ == "__main__":
    test()
