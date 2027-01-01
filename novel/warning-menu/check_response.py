"""Small independent checks for response menus. No Lean-generated input."""
from collections import Counter
from itertools import combinations, product


def require(ok, msg):
    if not ok:
        raise ValueError(msg)


def matches(x, y):
    return sum(a == b for a, b in zip(x, y, strict=True))


def overlaps(menu):
    return [matches(p, q) for p, q in combinations(menu, 2)]


def counts(menu):
    return [Counter(col) for col in zip(*menu, strict=True)]


def six():
    a = ["233", "113", "201", "022", "011", "000"]
    b = ["233", "212", "023", "101", "011", "000"]
    require(len(set(a)) == len(set(b)) == 6, "duplicate row")
    require(counts(a) == counts(b) and overlaps(a) == overlaps(b), "summaries")
    for x in product("0123", repeat=3):
        require(min(matches(x, p) for p in a) == int(x == tuple("003")), "A")
        require(min(matches(x, p) for p in b) == 0, "B")
    corrupted = b.copy()
    corrupted[1], corrupted[2] = corrupted[2], corrupted[1]
    require(counts(corrupted) == counts(a) and overlaps(corrupted) != overlaps(a),
            "labelled-distance control")


def attacks(menu, cap, budget):
    # Two plans, two sites. Each nonempty attack hits all selected old labels.
    sites = [set(col) for col in zip(*menu, strict=True)]
    choices = [[set(t) for i in range(cap+1) for t in combinations(s, i)]
               for s in sites]
    for attack in product(*choices):
        if sum(map(len, attack)) <= budget:
            yield {(p, j) for p, row in enumerate(menu)
                   for j, a in enumerate(row) if a in attack[j]}


def joint():
    new, old = ["00", "00"], ["10", "00"]
    for cap, budget, fail in [(2, 1, True), (2, 2, True), (2, 3, False)]:
        old_attacks = list(attacks(old, cap, budget))
        uncovered = [s for s in attacks(new, cap, budget)
                     if len({p for p, _ in s}) == 2
                     and not any(s <= t for t in old_attacks)]
        require(bool(uncovered) == fail, "shared budget")
        for j in range(2):
            local = all(any({pair for pair in s if pair[1] == j} <= t
                            for t in old_attacks) for s in attacks(new, cap, budget))
            require(local == (budget >= 2 or j == 1), "local comparison")


def matched():
    from math import comb
    a = ["01", "02", "10", "20", "23"]
    b = ["01", "02", "23", "20", "10"]
    require(overlaps(a) == overlaps(b), "block isometry")
    for x in product("0123", repeat=2):
        require(min(matches(p, x) for p in b[:4]) == 0, "zero response")
        require(min(matches(p, x) for p in a[:4]) <= 1, "ordinary response")
    require([matches(p, "00") for p in a] == [1, 1, 1, 1, 0], "forcing event")

    def enough(k, r, t):
        return (10*k <= 4**(r+1) and
                4**k * 2**r <= comb(k, t) * comb(k-t, t) * 3**(k-2*t))

    require(enough(1000, 6, 54), "capacity")
    require(not enough(1000, 6, 53), "one fewer copy")
    require(not enough(1000, 5, 54), "one fewer tag site")
    require(enough(10000, 8, 513), "large capacity")
    require(not enough(10000, 8, 512), "large capacity control")
    require(1000*9486 > 474*20009, "larger strict gap")
    require(100*945 > 47*2007, "strict gap")


if __name__ == "__main__":
    six()
    matched()
    joint()
    print("PASS: six plans, 64 outages, packing capacity, shared budget boundary and controls")
