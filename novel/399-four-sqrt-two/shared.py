"""Sharp constructions for the cost of realizing t simultaneous extensions."""
from itertools import combinations, product
from blocks import ROWS, SIGNS, dirs, require, separates, tri

# Each record gives home rows, outgoing signs, incoming pattern and triples.
DOUBLE = (('0121111', '2011111', '1201111', '0212222', '1022222', '2102222',
           '2220121', '2222011', '2221201', '1110212', '1111022', '1112102',
           '0001110', '1110000', '2222220'), '111222222111221', '1112221', (0, 3))
SINGLE = (ROWS, SIGNS, '1111', (0,))
SPARE = (('0','0'), '12', '1', ())


def reverse(w):
    return w.translate(str.maketrans('12', '21'))


def local(block):
    rows, signs, pattern, starts = block
    require(len(rows) == len(signs))
    require(all(len(w) == len(pattern) and '0' in w for w in rows))
    require(tri(rows))
    for i, j in combinations(range(len(rows)), 2):
        if signs[i] == signs[j]:
            require(all(separates(rows[i], rows[j], s) for s in (pattern, reverse(pattern))))
    n = len(pattern)
    require(dirs(rows, '0'*n) == set(range(n - int(bool(starts)))))
    for j in starts:
        mask = '0'*j + '111' + '0'*(n-j-3)
        require(dirs(rows, mask) == set(range(j, j+3)) | {n-1})


def make(d, t):
    require(d >= 5)
    require(0 <= t <= d//3)
    r = d - 3*t
    blocks = [DOUBLE]*(t//2) + [SINGLE]*(t%2) + [SPARE]*r
    code, triples, paired = [], [], set()
    offset = 0
    for i, (rows, signs, pattern, starts) in enumerate(blocks):
        n = len(pattern)
        paired.update(range(offset, offset + n - int(bool(starts))))
        triples.extend((offset + a, offset + n - 1) for a in starts)
        for w, sign in zip(rows, signs, strict=True):
            code.append(''.join(w if j == i else p if (sign == '1') == (i < j) else reverse(p)
                                for j, (_, _, p, _) in enumerate(blocks)))
        offset += n
    return code, triples, paired


def check(d, t, exhaustive=False):
    code, triples, paired = make(d, t)
    n = d + (t+1)//2
    require(len(code) == len(set(code)) == 2*d + t + (t+1)//2)
    require(all(len(x) == n for x in code))
    require(tri(code))
    require(dirs(code, '0'*n) == paired and len(paired) == d)
    require(len(triples) == t)
    for j, k in triples:
        mask = '0'*j + '111' + '0'*(n-j-3)
        require(dirs(code, mask) == {j, j+1, j+2, k})
    if exhaustive:
        live = set()
        for S in combinations(sorted(paired), 3):
            for a in product('012', repeat=3):
                if a == ('0',)*3:
                    continue
                q = ['0']*n
                for j, b in zip(S, a, strict=True):
                    q[j] = b
                D = dirs(code, q)
                if set(S) <= D and len(D) >= 4:
                    live.add(S)
        require(live == {(j,j+1,j+2) for j, _ in triples})


if __name__ == '__main__':
    for block in (DOUBLE, SINGLE, SPARE):
        local(block)
    print('PASS local checks for all three block types')
    for d in range(5, 32):
        check(d, d//3, exhaustive=d <= 12)
        if d <= 16:
            for t in range(d//3):
                check(d, t, exhaustive=d <= 10)
    print('PASS both costs, all word triples at d = 5..31, all t through d = 16, all alternate masks through d = 10 and at maximum t through d = 12')
