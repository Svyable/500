"""Independent census for LocalEight.counterexample, reading the Lean lines."""
from collections import Counter
from itertools import combinations
from pathlib import Path
import re


def require(ok, reason):
    if not ok:
        raise RuntimeError(reason)


def main():
    text = Path(__file__).with_name("LocalEight.lean").read_text()
    block = text.split("def table :", 1)[1].split("theorem pair_data", 1)[0]
    lines = [frozenset(map(int, s.split(","))) for s in re.findall(r"\{([0-9,]+)\}", block)]
    points = frozenset(range(40))
    require(len(lines) == 130 and all(len(l) == 4 and l <= points for l in lines), "lines")
    join = {(x, y): l for l in lines for x in l for y in l if x != y}
    require(len(join) == 40*39, "pairs")
    cones = {frozenset.union(*(join[x, y] for y in l)) for l in lines for x in points - l}
    flats = [a for a in cones if len(a) == 13 and all(len(a & l) in (1, 4) for l in lines)]
    require(len(flats) == 8, "flat count")
    mult = [sum(l <= a for a in flats) for l in lines]
    require(mult == [1]*48 + [2]*28 + [0]*54, "line classes")

    stars = [[i for i, l in enumerate(lines) if v in l] for v in range(40)]
    covered = set()

    def extend(todo, chosen):
        if not todo:
            covered.update(combinations(sorted(chosen), 2))
            return 1
        return sum(extend(todo - lines[i], chosen + [i])
                   for i in stars[min(todo)] if lines[i] <= todo)

    total = extend(points, [])
    pairs = {(i, j) for i, j in combinations(range(130), 2) if not lines[i] & lines[j]}
    failures = Counter(tuple(sorted((mult[i], mult[j]))) for i, j in pairs - covered)
    require(total == 1128 and len(pairs) == 5265, "spread or pair count")
    require(failures == {(0, 0): 216, (0, 2): 48}, "wrong failures")
    require(sum(j < 76 for i, j in pairs) == 1686, "internal pairs")
    print("Eight flats, 1128 spreads. All 1686 internal pairs extend. 264 other pairs fail.")


if __name__ == "__main__":
    main()
