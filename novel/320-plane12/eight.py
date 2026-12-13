"""A design with exactly eight flats. Independent check using only the 130 lines."""
from collections import Counter
from itertools import combinations
from pathlib import Path


def require(p, msg):
    if not p:
        raise RuntimeError(msg)


def check(lines):
    points = frozenset(range(40))
    joins = {}
    require(len(lines) == 130, "line count")
    for line in lines:
        require(line <= points and len(line) == 4, "line size or range")
        for i, j in combinations(line, 2):
            require((i, j) not in joins, "multiple joins")
            joins[i, j] = joins[j, i] = line
    require(len(joins) == 40*39, "missing join")
    cones = {frozenset().union(*(joins[x, y] for y in line))
             for line in lines for x in points - line}
    require(all(len(a) == 13 for a in cones), "cone size")
    # A flat must contain a line and an off-line point and hence their cone.
    flats = [a for a in cones if all(len(a & b) in (0, 1, 4) for b in lines)]
    require(len(flats) == 8, "number of flats")
    require(max(sum(b <= a for a in flats) for b in lines) == 2, "line bound")
    print("Eight closed 13-sets, at most two on a line.")
    for a in sorted(map(sorted, flats)):
        print(*a)

    through = [[i for i, line in enumerate(lines) if x in line] for x in range(40)]

    def spreads(left, chosen):
        if not left:
            yield tuple(sorted(chosen))
            return
        for i in through[min(left)]:
            if lines[i] <= left:
                yield from spreads(left - lines[i], chosen + [i])

    extensions = Counter()
    num = 0
    for s in spreads(points, []):
        extensions.update(combinations(s, 2))
        num += 1
    missed = [(i, j) for i, j in combinations(range(130), 2)
              if lines[i].isdisjoint(lines[j]) and not extensions[i, j]]
    require(num == 720 and len(missed) == 1531, "spread census")
    i, j = missed[0]
    print("720 spreads. 1531 disjoint pairs have no spread, including",
          sorted(lines[i]), sorted(lines[j]))


if __name__ == "__main__":
    data = Path(__file__).with_name("eight.txt").read_text().splitlines()
    check([frozenset(map(int, row.split())) for row in data])
