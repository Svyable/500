"""Exact six-term signed-support test. Python 3.10+, NumPy, no optimizer.

Run with python3 check_sparse.py 6. See Six.md for the reduction from
arbitrary fields to the finite tests, and check_222.py for a direct witness.
"""
import argparse
from collections import Counter
from itertools import combinations, permutations, product

import numpy as np

P = list(permutations(range(6)))
INDEX = {p: i for i, p in enumerate(P)}
S3 = tuple(range(6))  # lexicographically first six fix 0,1,2
EPS = (1, -1, -1, 1, 1, -1)
EXPECTED = {1: 1, 2: 5, 3: 23, 4: 183, 5: 766, 6: 2176}


def require(condition, message):
    if not condition:
        raise ValueError(message)


def compose(p, q):
    return tuple(p[j] for j in q)


def indices(mask):
    while mask:
        bit = mask & -mask
        yield bit.bit_length() - 1
        mask -= bit


def families():
    """Close under allowed edges and retain one family per conjugacy orbit."""
    conjugates = []
    for g in P:
        inverse = tuple(g.index(i) for i in range(6))
        conjugates.append([INDEX[compose(compose(g, p), inverse)] for p in P])
    conjugates = np.array(conjugates, dtype=np.int16)
    edges = [[0] * 6 for _ in range(6)]
    for i, p in enumerate(P):
        for j, k in enumerate(p):
            edges[j][k] |= 1 << i

    queue = [(0,)]
    seen = set(queue)
    cursor = 0
    while cursor < len(queue):
        family = queue[cursor]
        cursor += 1
        allowed = [0] * 6
        for a in family:
            for j, k in enumerate(P[a]):
                allowed[j] |= edges[j][k]
        for i, p in enumerate(P):
            if i in family:
                continue
            mask = (1 << len(P)) - 1
            for j, k in enumerate(p):
                mask &= allowed[j] | edges[j][k]
            if mask.bit_count() > 6:
                continue
            enlarged = tuple(indices(mask))
            if enlarged in seen:
                continue
            images = np.sort(conjugates[:, enlarged], axis=1)
            seen.update(map(tuple, images.tolist()))
            queue.append(enlarged)
    counts = Counter(map(len, queue))
    require(counts == EXPECTED and len(seen) == 2098991, (counts, len(seen)))
    print('Labeled families', len(seen), 'conjugacy representatives', dict(counts), flush=True)
    return queue


def weight(p):
    """W(p)/384 modulo five. An odd cycle kills the mass."""
    seen = set()
    w = 1
    for i in range(6):
        if i in seen:
            continue
        a, length = i, 0
        while a not in seen:
            seen.add(a)
            length += 1
            a = p[a]
        if length % 2:
            return 0
        w = 2 * w % 5
    return w


def score_rows():
    weights = list(map(weight, P))
    return np.array([[weights[INDEX[compose(t, r)]] for r in P] for t in P],
                    dtype=np.int16)


def check_families(reps, rows):
    require(np.count_nonzero(rows[0]) == 225, 'Identity control')
    exceptions = []
    for size in range(2, 7):
        # Project to F5, normalize the identity coefficient to one,
        # keep a second coefficient nonzero, and exclude total zero.
        vectors = np.array([(1,) + v for v in product(range(5), repeat=size - 1)
                            if any(v) and (1 + sum(v)) % 5], dtype=np.int16)
        minimum = 720
        for group in reps:
            if len(group) != size:
                continue
            block = rows[list(group)]
            # Base-five indices distinguish columns, including leading zeros
            # because the column length is fixed. Count equal columns once.
            key = (5 ** np.arange(size, dtype=np.int32)) @ block
            _, columns, freq = np.unique(key, return_index=True, return_counts=True)
            support = (vectors @ block[:, columns]) % 5 != 0
            counts = support @ freq
            minimum = min(minimum, int(counts.min()))
            if counts.min() < 270:
                exceptions.append((group, int((counts < 270).sum())))
        require(minimum == (222 if size == 6 else 270), (size, minimum))
        print('Terms', size, 'vectors per family', len(vectors), 'minimum', minimum,
              flush=True)
    require(exceptions == [(S3, 59)], exceptions)
    print('Only the S3 block has projected support below 270', exceptions)


def check_block(rows):
    """Classify the exceptional block by projection and the determinant equation."""
    block = rows[list(S3)]
    require(not np.any(np.array(EPS) @ block % 5), 'Alternating relation')
    reduced = np.array([((1 - sum(v)) % 5, 0) + v
                        for v in product(range(5), repeat=4)], dtype=np.int16)
    masks = (reduced @ block) % 5 != 0
    small = masks.sum(axis=1) < 270
    require(int(small.sum()) == 15, 'Reduced vectors')
    union = min(int((x | y).sum()) for x, y in combinations(masks[small], 2))
    require(union == 312, 'Pairwise union')
    print('Reduced vectors', len(reduced), 'small', int(small.sum()),
          'minimum pairwise support union', union)

    types = Counter()
    for u, mask in zip(reduced[small], masks[small]):
        a, b, c, d, e, f = map(int, u)
        # prod(even coefficients) + prod(odd coefficients) = 0
        # for signed determinant terms c_i = u_i + t * EPS_i.
        linear = (a*d + a*e + d*e - b*c - b*f - c*f) % 5
        constant = (a*d*e + b*c*f) % 5
        disc = (linear*linear - 4*constant) % 5
        types[int(mask.sum()), disc] += 1
        if disc == 0:
            root = (-3 * linear) % 5  # 3 is the inverse of 2
            require(sum((int(x) + root*z) % 5 != 0 for x, z in zip(u, EPS)) == 1,
                    'Double root must give a one-term vector')
    require(types == {(222, 2): 9, (225, 0): 6}, types)
    print('Counts by (support, discriminant)', dict(types))

    # The displayed example in Six.md uses elements (constant, coefficient of a).
    # Its normalized signed coefficients sum to one. Left and right relabeling
    # realize 18 distinct solutions, saturating the upper bound 9 times 2.
    witness = ((1, 1), (0, 4), (0, 4), (4, 1), (4, 1), (2, 4))
    triples = list(permutations(range(3)))
    orbit = {tuple(witness[triples.index(compose(g, compose(p, h)))]
                   for p in triples) for g, h in product(triples, repeat=2)}
    require(len(orbit) == 18, 'Witness orbit')
    for coeff in orbit:
        matrix = np.array(coeff, dtype=np.int16)
        require(tuple(matrix.sum(axis=0) % 5) == (1, 0), 'Normalization')
        require(np.all(matrix.any(axis=1)), 'All terms must survive')
        values = (matrix.T @ block) % 5
        require(np.count_nonzero(values.any(axis=0)) == 222, 'Orbit support')
    print('Normalized witness vectors under row and column permutations', len(orbit))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('terms', nargs='?', default=6, type=int, choices=[6])
    parser.parse_args()
    rows = score_rows()
    check_block(rows)
    check_families(families(), rows)
    print('Six-term field dichotomy and equality checks passed')


if __name__ == '__main__':
    main()
