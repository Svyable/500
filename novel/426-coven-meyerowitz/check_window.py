"""Independent checks for the quadratic extension theorem. No optimizer needed."""
from itertools import product
from math import comb


def check(value, reason):
    if not value:
        raise ArithmeticError(reason)


def run(tile, state):
    d = tile[-1]
    visited = set()
    while state not in visited:
        visited.add(state)
        bit = 1 - sum(state[d - a] for a in tile[1:])
        if bit < 0:
            return len(visited) - 1
        state = state[1:] + (bit,)
    return None


def small():
    total = good = 0
    for d in range(1, 10):
        longest = -1
        w = comb(d + 1, 2) + 1
        for mask in range(1 << (d - 1)):
            tile = [0] + [i + 1 for i in range(d - 1) if mask >> i & 1] + [d]
            for state in product((0, 1), repeat=d):
                n = run(tile, state)
                total += 1
                if n is None:
                    good += 1
                else:
                    check(n < w, (tile, state, n, w))
                    longest = max(longest, n)
        print(f"D={d}  longest doomed patch={longest}  sufficient window={w}")
    print(f"{total} masks with initial words, {good} extendible, {total-good} blocked")


def obstruction(k):
    p, q = 4*k+1, 3*k+1
    a, b = 3*p, 2*q
    tile = [0, b, 2*b, a, a+b, a+2*b]
    d, period = max(tile), 6*p*q
    check(8*period + 1 == d*d and len(set(tile)) == 6, k)
    check({x % 6 for x in tile} == set(range(6)), k)
    def x(t):
        return (int(t % 6 == 0) + ((t-a) % (2*a) == 0) - (t % (2*a) == 0)
                + ((t-b) % (3*b) == 0) - (t % (3*b) == 0))
    word = [x(i) for i in range(period)]
    check(word[0] == -1 and set(word[1:]) <= {0, 1}, k)
    check(all(sum(word[t-i] for i in tile) == 1 for t in range(period)), k)
    word[0] = 0
    check(sum(word[d-i] for i in tile) == 2, k)
    check(sum(word[-i] for i in tile) == 2, k)
    length = period-1-d
    check(8*length == d*d - 8*d - 9, k)
    return length


if __name__ == "__main__":
    small()
    results = [obstruction(k) for k in [*range(1, 11), 23, 47, 100]]
    print(f"{len(results)} lower-bound checks, longest local cover {max(results)}")
