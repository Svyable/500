"""Exhaust the normalized equality case of Subplanes.lean using integer sets.

This separate computation is not an input to the Lean proofs.
"""
from itertools import combinations

U = frozenset(range(10))


def subsets(s, n):
    return map(frozenset, combinations(sorted(s), n))


def require(condition, message):
    if not condition:
        raise RuntimeError(message)


# Relabel the four blocks through 0,9 by pairing the remaining eight symbols.
PENCIL = {frozenset((0, 9, i, i + 1)) for i in (1, 3, 5, 7)}
TRIPLES = sorted(subsets(U, 3), key=lambda t: (9 not in t, sorted(t)))


def extend(remaining, blocks):
    if not remaining:
        yield blocks
        return
    t = next(t for t in TRIPLES if t in remaining)
    for i in sorted(U - t):
        block = t | {i}
        covered = set(subsets(block, 3))
        if covered <= remaining:
            yield from extend(remaining - covered, blocks | {block})


def reconstruct(blocks):
    """Lines forced by the 4-support intersections of sizes 2, 1, 0."""
    require(len(blocks) == 30 and all(len(b) == 4 and b <= U for b in blocks),
            "invalid supports")
    require(all(sum(t <= b for b in blocks) == 1 for t in TRIPLES), "bad triple")
    points = blocks | set(subsets(U, 1))
    lines = set()
    for x, y in combinations(blocks, 2):
        common = x & y
        if len(common) == 2:
            line = {z for z in blocks if common <= z}
        elif len(common) == 1:
            line = {x, common} | {z for z in blocks if z & x == common}
        else:
            line = {x, y} | set(subsets(U - x - y, 1))
        require(len(line) == 4 and {x, y} <= line, "line not forced")
        lines.add(frozenset(line))
    require(len(lines) == 130, "line count")
    joins = {}
    for line in lines:
        for pair in subsets(line, 2):
            require(pair not in joins, "repeated join")
            joins[pair] = line
    require(len(joins) == 780, "missing join")
    return points, lines, joins


def audit(blocks):
    points, lines, joins = reconstruct(blocks)
    given = {frozenset(x for x in points if i in x) for i in U}

    def closed(s):
        return len(s) == 13 and all(len(l & s) < 2 or l <= s for l in lines)

    require(len(given) == 10 and all(map(closed, given)), "plane reconstruction")
    require(max(sum(l <= a for a in given) for l in lines) == 2, "selected capacity")
    # Any 13-flat contains a line and a point outside it. Inside a flat
    # their cone has size 1 + 4*3 = 13, hence enumerates the entire flat.
    flats = set()
    for l in lines:
        for x in points - l:
            cone = frozenset().union(*(joins[frozenset((x, y))] for y in l))
            require(len(cone) == 13, "cone size")
            flats.add(cone)
    require(len(flats) == 40 and given <= flats and all(map(closed, flats)),
            "unexpected closure")
    require(all(sum(l <= a for a in flats) == 4 for l in lines), "full capacity")


def main():
    left = set(TRIPLES) - {t for b in PENCIL for t in subsets(b, 3)}
    tables = list(extend(left, PENCIL))
    require(len(tables) == len(set(map(frozenset, tables))) == 24, "normalization count")
    for table in tables:
        audit(table)
    # A missing block must be rejected even under python -O.
    try:
        reconstruct(tables[0] - {next(iter(PENCIL))})
    except RuntimeError as e:
        require(str(e) == "invalid supports", "unexpected control failure")
    else:
        raise RuntimeError("accepted incomplete table")
    print("24 labelled completions. Each has 130 lines and 40 closed 13-sets.")
    print("Maximum selected multiplicity 2. Full multiplicity 4 on every line.")


if __name__ == "__main__":
    main()
