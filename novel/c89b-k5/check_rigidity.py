"""Exact mask checks for the K5 lift rigidity argument. Python 3.10+, no packages."""
from collections import Counter

# Pinho's two masks, with the lift convention of nütz.
H = 10513395066818275147826100799711769550310436362030798385808594331071048783742
F = 113299068871412234784801180163379913387740185564219921975932157778020270080
U = (0, 27, 45, 54)


def require(ok, proof):
    if not ok:
        raise ValueError(proof)


def parity(x):
    return x.bit_count() % 2


def sign(x, y):
    if parity(x & 73):
        x, y = y, x
    return (-1)**((parity(x & 142) * parity(y & 135)) ^ (parity(x & 9) * parity(y & 9)))


def color(x, y, n):
    d = (x ^ y) % 256
    if (F >> d) & 1:
        if n == 256 or sign(x,y) != (-1)**((x ^ y) >> 8):
            return 1  # variable
        return 2  # fixed red
    return 2 * ((H >> d) & 1)  # fixed blue = 0


def bits(a):
    while a:
        x = a & -a
        yield x.bit_length()-1
        a ^= x


def check(n):
    X = range(n)
    col = [[color(x,y,n) for y in X] for x in X]
    # Integer bit vectors for fixed blue, variable, fixed red.
    rows = [[sum(1 << y for y in X if col[x][y] == c) for x in X] for c in range(3)]
    variable = rows[1]
    edges = [(x,y) for x in X for y in bits(variable[x])]
    require(len(edges) == 16*n, n)
    for x in X:
        require(variable[x].bit_count() == 16, x)
        for y in X:
            require(col[x][y] == col[y][x], ('symmetry',x,y))
            if col[x][y] == 1:
                require(parity((x ^ y) & 73) == 1, ('bipartite',x,y))
                require(sign(x,y) == sign(y,x), ('sign symmetry',x,y))
        for u in U:
            require(variable[x] == variable[x ^ u], ('twins',x,u))
            require(col[x][x ^ u] == 0, ('blue',x,u))
    groups = {min(x ^ u for u in U) for x in X}
    left = sorted(g for g in groups if parity(g & 73) == 0)
    def nbr(g):
        return {min(y ^ u for u in U) for y in bits(variable[g])}
    clusters = {g:nbr(g) for g in groups}
    for g in groups:
        require(len(clusters[g]) == 4, ('degree',g))
        for x in [g ^ u for u in U]:
            require(set(bits(variable[x])) == {y ^ u for y in clusters[g] for u in U},
                    ('complete block',x))
    if n == 256:
        loads = Counter()
        for g in left:
            for h in left:
                if g >= h:
                    continue
                C = clusters[g] & clusters[h]
                if not C:
                    continue
                require(len(C) == 2, ('cluster square',g,h))
                r,s = sorted(C)
                require((g ^ h ^ r ^ s) in U, ('missing matching',g,h,r,s))
                for a in (g,h):
                    for b in (r,s):
                        loads[a,b] += 1
        require(all(loads[g,r] == 3 for g in left for r in clusters[g]), 'squares per block')
        require(len(loads) == 128, 'blocks')
        print('256 blocks, 128 variable cluster pairs,',sum(loads.values())//4,'cluster squares')
        # Columns index unoriented variable edges, written left-to-right.
        columns = {(x,y): 1 << i for i,(x,y) in
                   enumerate((x,y) for x,y in edges if parity(x & 73) == 0)}
        require(len(columns) == 2048, 'switching columns')
        remaining = set(X)
        components = 0
        while remaining:
            stack = [remaining.pop()]
            components += 1
            while stack:
                x = stack.pop()
                for y in bits(variable[x]):
                    if y in remaining:
                        remaining.remove(y)
                        stack.append(y)
        require(components == 4, 'components')
        basis = {}
        equations = 0
    # Pairwise intersection masks indexed by number of variable factors.
    # A common neighbor of the four-cycle is the intersection of the masks
    # for its two opposite pairs, in the common color of the diagonals.
    def pair(c,x,z):
        a,b = rows[c],variable
        return (a[x]&a[z], (a[x]&b[z]) | (b[x]&a[z]), b[x]&b[z])

    counts = Counter()
    for x in X:
        for z in X:
            common = tuple(bits(variable[x] & variable[z]))
            if not common:
                continue
            c = col[x][z]
            if (x ^ z) in U:
                require(c == 0 and len(common) == 16, ('same',x,z))
            else:
                require(c == 2 and len(common) == (8 if n==256 else 4), ('different',x,z))
            tables = pair(c,x,z)
            for y in common:
                for w in common:
                    require(col[y][w] == (0 if (y ^ w) in U else 2), ('class',x,y,z,w))
                    if c != col[y][w]:
                        counts['mixed'] += 1
                        continue
                    counts['red' if c == 2 else 'blue'] += 1
                    if n == 256:
                        prod = sign(x,y)*sign(z,y)*sign(x,w)*sign(z,w)
                        require(prod == 1-c, ('rectangle',x,y,z,w))
                    if c == 2:
                        require(n == 256, ('unexpected red',x,y,z,w))
                        if x < z and y < w and (x,y) in columns and (x ^ z) != (y ^ w):
                            equations += 1
                            v = columns[x,y] ^ columns[x,w] ^ columns[z,y] ^ columns[z,w]
                            while v and v.bit_length() in basis:
                                v ^= basis[v.bit_length()]
                            if v:
                                basis[v.bit_length()] = v
                    coeff = [0]*5
                    for j,a in enumerate(pair(c,y,w)):
                        for i,b in enumerate(tables):
                            coeff[i+j] += (a&b).bit_count()
                    if c == 2:
                        expect = [16 if (x ^ z) != (y ^ w) else 0,0,0,0,0]
                    else:
                        d, e = x ^ z, y ^ w
                        value = 56 if d==e==0 else (24 if d==0 or e==0 or d==e else 8)
                        expect = [value*(n//256),0,8,0,0]
                    require(coeff == expect, ('coefficient',x,y,z,w,coeff,expect))
    if n == 256:
        require(equations == 18432 and len(basis) == 1796, 'binary rank')
        print('Sign equations',equations,'rank',len(basis),'components',components)
        require(48-23-13 == 12 and 48-36 == 12 and 2*72-2*39-29 == 37, 'slacks')
    print(n, 'blocks, ordered fractional edges',len(edges), 'cycle diagonals',dict(counts))

if __name__ == '__main__':
    check(256)
    check(512)
