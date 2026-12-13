"""Independent signed count for the two- and three-cell contractions."""
from itertools import permutations
from math import factorial


def sign(row):
    return (-1) ** sum(a > b for i, a in enumerate(row) for b in row[i+1:])


def reduced(n):
    # First row and column fixed. Each bit encodes a (column, symbol).
    def mask(row):
        return sum(1 << (n*j+a) for j, a in enumerate(row))

    first = tuple(range(n))
    choices = [[] for _ in first]
    for row in permutations(first):
        if all(i != a for i, a in enumerate(row)):
            choices[row[0]].append((row, mask(row), sign(row)))

    def visit(rows, used, parity):
        if len(rows) == n:
            for column in zip(*rows):
                parity *= sign(column)
            yield parity
            return
        for row, bits, s in choices[len(rows)]:
            if not used & bits:
                yield from visit(rows + [row], used | bits, parity * s)

    yield from visit([first], mask(first), 1)


def quotient(n, d):
    q, r = divmod(n, d)
    if r:
        raise ArithmeticError((n, d))
    return q


def run():
    signs = list(reduced(6))
    counts = (signs.count(1), signs.count(-1))
    total = sum(signs) * factorial(6) * factorial(5)
    one = quotient(total, 6)
    same = quotient(one, 5)
    diff = quotient(one - same, 5)
    aaa = quotient(same, 4)
    aab = quotient(same - aaa, 5)
    abc = quotient(diff - 2*aab, 4)
    pair = (diff, same - diff)
    triple = (abc, aab - abc, quotient(aaa - 3*aab + 2*abc, 2))
    print("Reduced (+,-), unrestricted difference:", counts, total)
    print("Trace coefficients:", pair, triple)
    if (counts, total, pair, triple) != (
            (5856, 3552), 199065600, (5308416, 1327104), (829440, 165888, 165888)):
        raise ValueError("Signed counts or trace coefficients changed")
    if tuple(x % 5 for x in pair + triple) != (1, 4, 0, 3, 3):
        raise ValueError("Wrong residues")


if __name__ == "__main__":
    run()
