"""Direct integer evaluation of the marked tensors on matrix units.

No trace formula is used in the summation. A mark (i,j) fixes input j
and replaces it by output i in the corresponding diagonal cell.
"""
from functools import cache
from itertools import permutations

from check_marks import sign


def evaluator(n):
    if n % 2:
        raise ValueError("Expected even order")
    rows = [(p, sign(p)) for p in permutations(range(n))]
    bits = [1 << a for a in range(n)]
    inversions = [[(-1) ** (s >> (a+1)).bit_count() for a in range(n)]
                  for s in range(1 << n)]

    @cache
    def choices(mark):
        if mark is None:
            return rows
        i, j = mark
        return [((i,) + p[1:], parity) for p, parity in rows if p[0] == j]

    def canonical(used, todo, pos):
        # Move the next marked columns to the front in order. The remaining
        # free columns may be sorted, since all future row signs transform
        # by the same permutation and the product of column signs is fixed.
        m = len(todo)
        used = used[1:] + used[:1]
        factor = (-1) ** ((n-1) * (n-pos))
        free = used[m:]
        if (n-pos) % 2:
            if len(set(free)) < len(free):
                return 0
            factor *= sign(free)
        return factor * visit(used[:m]+tuple(sorted(free)), todo, pos)

    @cache
    def visit(used, todo, pos):
        if pos == n:
            return 1
        result = 0
        for row, parity in choices(todo[0] if todo else None):
            out = []
            # Each previous entry larger than the new symbol adds one
            # column inversion. Repeated symbols have zero determinant.
            for s, a in zip(used, row):
                if s & bits[a]:
                    break
                out.append(s | bits[a])
                parity *= inversions[s][a]
            else:
                result += parity * canonical(tuple(out), todo[1:], pos+1)
        return result

    return lambda marks: visit((0,)*n, marks, 0)


def run(n):
    evaluate = evaluator(n)
    a, b, c = (0, 0), (1, 1), (2, 2)
    x, y = (0, 1), (1, 0)
    reps = [(a, a), (a, b), (x, y), (a, a, a), (a, a, b), (a, b, c),
            (x, y, a), (x, y, c), (x, (1, 2), (2, 0))]
    values = tuple(evaluate(marks) for marks in reps)
    print("Direct matrix unit contractions, order", n, values)
    expected = {
        4: (48, 32, 16, 24, 8, 8, 8, 0, 8),
        6: (6635520, 5308416, 1327104, 1658880, 995328, 829440, 331776, 165888, 165888)
    }
    if values != expected[n]:
        raise ValueError("Unit contraction mismatch")


if __name__ == "__main__":
    run(4)
    run(6)
