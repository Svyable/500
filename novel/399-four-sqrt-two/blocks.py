"""Independent finite checks and witnesses for every degree d >= 5."""
from itertools import combinations, product

ROWS = ('0121', '2011', '1201', '0212', '1022', '2102', '0000', '2220')
SIGNS = '11122221'


def require(p):
    if not p:
        raise ValueError('failed block check')


def separates(x, y, z):
    return any(len(set(col)) == 3 for col in zip(x, y, z, strict=True))


def tri(code):
    return all(separates(*triple) for triple in combinations(code, 3))


def dirs(code, q):
    counts = [0] * len(q)
    for w in code:
        hits = [j for j, (x, y) in enumerate(zip(w, q, strict=True)) if x == y]
        if len(hits) == 1:
            counts[hits[0]] += 1
    require(max(counts) <= 2)
    return {j for j, c in enumerate(counts) if c == 2}


def outside(s, forward):
    return s if forward else ('2' if s == '1' else '1')


def build(d):
    """Use full blocks, then shorten the final block if necessary."""
    require(d >= 5)
    m, r = divmod(d, 3)
    widths = [4] * m + ([r] if r else [])
    code = []
    for i, width in enumerate(widths):
        for k, (local, sign) in enumerate(zip(ROWS, SIGNS, strict=True)):
            if width < 4 and (k >= 6 or k % 3 >= width):
                continue
            code.append(''.join(local[:w] if i == j else outside(sign, i < j) * w
                                for j, w in enumerate(widths)))
    return code


def check(d):
    code = build(d)
    m, r = divmod(d, 3)
    n = d + m
    require(len(code) == len(set(code)) == 2 * n)
    require(all(len(w) == n for w in code))
    require(tri(code))
    q = '0' * n
    require(dirs(code, q) == {j for j in range(n) if j % 4 != 3})
    for i in range(m):
        mask = '0' * (4*i) + '111' + '0' * (n - 4*i - 3)
        require(dirs(code, mask) == set(range(4*i, 4*i + 4)))
    return len(code)


def all_local_cases():
    require(tri(ROWS))
    require(all('0' in w for w in ROWS))
    require(dirs(ROWS, '0000') == {0, 1, 2})
    require(dirs(ROWS, '1110') == {0, 1, 2, 3})
    for i, j in combinations(range(8), 2):
        if SIGNS[i] == SIGNS[j]:
            for s in '12':
                require(separates(ROWS[i], ROWS[j], s*4))
    # Every orientation of the three inter-block edges, including cycles.
    # At some block the two incoming signs differ.
    for x, y, z in product('12', repeat=3):
        for a, b, c in product((False, True), repeat=3):
            require(outside(x, a) != outside(z, not b) or
                    outside(y, b) != outside(x, not c) or
                    outside(z, c) != outside(y, not a))
    require(not tri(ROWS[:-1] + (ROWS[0],)))


if __name__ == '__main__':
    all_local_cases()
    print('PASS all local cases and 64 signed triangles')
    for d in range(5, 32):
        check(d)
    print('PASS d = 5 through 31, including both nonzero residues')
