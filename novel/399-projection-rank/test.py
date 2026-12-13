"""Independent finite regression controls. No input to Lean."""
from itertools import combinations, product
from math import comb
from collections import Counter


def require(ok):
    if not ok:
        raise ValueError("failed finite regression control")


def valid(words):
    return all(any(len(set(c)) == 3 for c in zip(*t)) for t in combinations(words, 3))


def support(x, y):
    return sum(1 << i for i, (a, b) in enumerate(zip(x, y)) if a != b)


def audit(words, n):
    counts = Counter(support(x, y) for x, y in combinations(words, 2))
    for s in range(1 << n):
        w = s.bit_count()
        seen = {tuple(x[i] for i in range(n) if not s >> i & 1) for x in words}
        loss = len(words) - len(seen)
        require(2 * counts[s] <= 3 * loss <= 3 * (1 << w))
        for x in words:
            require(sum(x != y and support(x, y) == s for y in words) <= 2)
    for r in range(n + 1):
        kept = []
        for x in words:
            if all(support(x, y).bit_count() > r for y in kept):
                kept.append(x)
        require(len(words) - len(kept) <= sum(comb(n, i) for i in range(r + 1)))


total = 0
for n in range(3):
    ambient = list(product(range(3), repeat=n))
    for size in range(len(ambient) + 1):
        for words in combinations(ambient, size):
            if valid(words):
                audit(words, n)
                total += 1
tetra = [(a, b, (a+b) % 3, (a+2*b) % 3) for a, b in product(range(3), repeat=2)]
require(valid(tetra))
audit(tetra, 4)
require(sum(len(set(t)) < 3 for t in product(range(9), repeat=3)) == 225)
require(not valid([(0, 0), (0, 1), (1, 0)]))
require((50*4000)**50 <= 5997**50 * 7**7 * 43**43)
require((50*4000)**50 > 5996**50 * 7**7 * 43**43)
require(4*(81**4*25**15)**25 <= (81**15)**25)
require(4*(81**4*25**15)**24 > (81**15)**24)
print(f"PASS: {total} trifferent sets of lengths 0–2, tetracode, negative and boundary controls")


def partial_box_controls():
    from itertools import permutations
    for s in range(16):
        off = [i for i in range(4) if not (s >> i & 1)]
        qs = list(product(range(3), repeat=len(off)))
        hits = {x: {q for q in qs if all(q[j] != x[i] for j, i in enumerate(off))}
                for x in tetra}
        for x in tetra:
            require(len(hits[x]) == 2**len(off))
            require(sum(len(hits[x] & hits[y]) for y in tetra if x != y) <= 16)
        for x, y, z in permutations(tetra, 3):
            a = support(x, y) & ~s
            b = support(x, z) & ~s
            c = support(y, z) & ~s
            joint = hits[x] & hits[y] & hits[z]
            require(len(hits[x] & hits[y]) == 2**(len(off) - a.bit_count()))
            if a & b & c:
                require(not joint)
            else:
                extra = (b & ~a).bit_count()
                require(len(joint) * 2**extra == len(hits[x] & hits[y]))
                if a.bit_count() <= b.bit_count():
                    require(c.bit_count() <= 2*extra)
    for n in range(400, 800):
        require(2*(n//20 + n//100 + 2) + n//100 <= 7*n//50)
        require(n//8 + n//100 + 2 <= 7*n//50)
    require(2*12000**796*4000**4 <= 11994**796*5997**4)
    require(3**13 - 1 > 2**20 > 2**16)
    require(4*comb(13, 2) + 28 + 60 == 400)
    require(min(12*3 + 28, (2*12-1)*3, 60) > 56)
    print("PASS: partial mask intersections, orientation, rounding and witness parameters")


partial_box_controls()


def spectrum_controls():
    # Check every assignment of three nonempty masks to a pair of labels.
    body = [(0,), (1,), (2,)]
    for tasks in product([1, 2, 3], repeat=2):
        x, y = (0, 0, 0), (0, 1, 1)
        extra = [u + tuple(2 if mask >> i & 1 else 0 for i in range(2))
                 for u, mask in zip(body[1:], tasks)]
        require(valid([x, y] + extra))
        require(Counter((support(x, y) & support(x, z) & support(y, z)) >> 1
                        for z in extra) == Counter(tasks))
    # Exhaust the one-pair optima in lengths 1 and 2, including full support.
    for n in (1, 2):
        words = list(product(range(3), repeat=n))
        x = words[0]
        for d in range(1, n+1):
            y = (1,)*d + (0,)*(n-d)
            for mask in range(1, 1 << d):
                pool = [z for z in words if
                        support(x, y) & support(x, z) & support(y, z) == mask]
                best = max(k for k in range(len(pool)+1) for zs in combinations(pool, k)
                           if valid((x, y) + zs))
                require(best == (2 if n > d else 1))
    require(2**5 * 4000**9 * 12000**981 <= 5999**9 * 11998**981)
    require(2 * 2**10 * 5**85 < 3**134)
    require(2 * 2**20 * 2**36 < 3**36)
    require(15**15 <= 40 * 14**14)
    for n in range(9000, 10800):
        require(n//900 + n//100 <= 2*(5*(n//900)+5))
        require(n - 9*(n//900) <= 981*(n//900))
    print("PASS: split masks, sharp fibers, greedy budgets and diversity exponents")


spectrum_controls()


def network_controls():
    from itertools import permutations
    from collections import defaultdict

    # All permutations matter, especially when the third vertex lies
    # on the shortest side. Check the lower extra-distance estimate.
    for x, y, z in permutations(tetra, 3):
        a, b, c = support(x, y), support(x, z), support(y, z)
        for block in range(16):
            if a & b & c & ~block:
                continue
            d, e, f = (s & ~block for s in (a, b, c))
            require(e.bit_count() + f.bit_count() ==
                    d.bit_count() + 2 * (e & ~d).bit_count())
    ends = (26, 27, 29, 33, 41, 57, 89, 153, 200)
    for lo, hi in zip(ends, ends[1:]):
        require(2 * lo - hi >= 25)
    require(2 * 11998**10000 <= 11999**10000)

    # Exhaust all families on five vertices at reduced thresholds.
    # Check closure under union and a case where first-pass counts
    # survive but recursive removal deletes everything.
    points = range(5)
    triples = list(combinations(points, 3))

    def prune(F):
        neighbors, labels, fibers = defaultdict(set), defaultdict(set), defaultdict(set)
        for team in F:
            for x, y, z in permutations(team):
                neighbors[x].add(y)
                labels[x, y].add(0)
                fibers[x, y, 0].add(z)
        return {team for team in F if all(len(neighbors[x]) >= 3 and
                len(labels[x, y]) >= 1 and len(fibers[x, y, 0]) >= 2
                for x, y, z in permutations(team))}

    closed = []
    cascades = 0
    for b in range(1 << len(triples)):
        F = {t for i, t in enumerate(triples) if b >> i & 1}
        step = prune(F)
        if step == F:
            closed.append(F)
        elif step and not prune(step):
            cascades += 1
    require(cascades > 0)
    require(len(closed) > 2)
    for F in closed:
        for G in closed:
            require(prune(F | G) == F | G)
    print(f"PASS: distance bands, {len(closed)} closed toy families, {cascades} two-step deletions")


network_controls()


def fixed_controls():
    from itertools import permutations
    require(2 * 2**125 * 5**1000 < 3**1570)
    require(2 * 2**250 * 2**430 < 3**430)
    # Independent small instance with two tags and two bodies per tag.
    def encode(a, v, j):
        tags = tuple(2*v if b == a else [c for c in range(3) if c != b].index(a)
                     for b in range(3))
        return (a,) + tags + sum((tetra[1+2*v+j] if b == a else tetra[0]
                                   for b in range(3)), ())

    parts = [[encode(a, v, j) for v, j in product(range(2), repeat=2)] for a in range(3)]
    require(valid(sum(parts, [])))
    def rainbow(u, v, w):
        return support(u, v) & support(u, w) & support(v, w)

    def options(u, v, w):
        return {s for s in parts[w[0]] if rainbow(u, v, s) == rainbow(u, v, w)}

    def pool(u, v, w):
        return options(u, v, w) | options(v, w, u) | options(w, u, v)

    for team in product(*parts):
        for x, y, z in permutations(team):
            require(rainbow(x, y, z) & 1 == 1)
            require(len(options(x, y, z)) == 2)
            require(len(pool(x, y, z)) == 6)
            require(all(pool(x, y, w) == pool(x, y, z) for w in options(x, y, z)))
    print("PASS: greedy costs and 384 ordered fixed-label states")


fixed_controls()


def shared_controls():
    # Three buckets, two tags and two copies per tag. Check every anchor.
    from itertools import permutations
    from collections import defaultdict
    parts = [list(product([a], range(2), range(3), range(2))) for a in range(3)]

    def label(triple):
        return tuple(v[1] for v in sorted(triple))

    def pool(triple):
        return frozenset((a, tag, b, r) for a, tag, b, _ in triple for r in range(2))

    stars = defaultdict(set)
    packets = defaultdict(set)
    labels = defaultdict(set)
    for triple in product(*parts):
        if sum(v[2] for v in triple) % 3:
            continue
        for x, y, z in permutations(triple):
            T = label(triple)
            stars[x, T].add(y)
            labels[x, y].add(T)
            packets[x, T].add(pool(triple))
    require(len(stars) == 36*4)
    require(all(len(t) == 2 for t in labels.values()))
    for (x, T), partners in stars.items():
        P = packets[x, T]
        arms = [{v for v in p if v[0] != x[0]} for p in P]
        require(len(P) == 3 and len(partners) == 12)
        require(sum(map(len, arms)) == len(partners))
        require(set.union(*arms) == partners)
    print("PASS: 144 shared-anchor stars, disjoint partner sets and exact counts")


shared_controls()
