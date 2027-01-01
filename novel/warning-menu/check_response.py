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
    for cap, budget, fail in [(2, 2, True), (2, 3, False), (2, 1, False)]:
        old_attacks = list(attacks(old, cap, budget))
        uncovered = [s for s in attacks(new, cap, budget)
                     if len({p for p, _ in s}) == 2
                     and not any(s <= t for t in old_attacks)]
        require(bool(uncovered) == fail, "shared budget")
        for j in range(2):
            for s in attacks(new, cap, budget):
                require(any({pair for pair in s if pair[1] == j} <= t
                            for t in old_attacks), "local comparison")


if __name__ == "__main__":
    six()
    joint()
    print("PASS: six plans, 64 outages, shared budget boundary and controls")
