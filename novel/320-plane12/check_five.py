"""Replay each passing design and link it to the Lean subset certificate."""
from collections import Counter
from itertools import combinations
from pathlib import Path
import re
import sys


def require(ok, reason):
    if not ok:
        raise RuntimeError(reason)


def check(f, masks):
    lines = {frozenset(i for i in range(40) if m >> i & 1) for m in masks}
    require(len(masks) == len(lines) == 130 and all(len(l) == 4 for l in lines),
            "bad line table")
    pairs = Counter(p for l in lines for p in combinations(sorted(l), 2))
    require(pairs == Counter(combinations(range(40), 2)), "missing or repeated pair")

    source = Path(__file__).with_name("Survivors.lean").read_text()
    block = source.split(f"def witness{f} :", 1)[1].split("theorem", 1)[0]
    cert = {frozenset(map(int, row.split(",")))
            for row in re.findall(r"\{([0-9,]+)\}", block)}
    require(len(cert) == 37 and cert <= lines, "missing Lean certificate")

    # Enumerate whole spreads, counting every extension of each disjoint pair.
    stars = [[l for l in masks if l >> i & 1] for i in range(40)]
    counts = Counter()

    def recurse(todo, chosen):
        if not todo:
            counts.update(combinations(sorted(chosen), 2))
            return 1
        i = todo.bit_length() - 1
        return sum(recurse(todo ^ l, chosen + [l]) for l in stars[i] if todo & l == l)

    n = recurse((1 << 40) - 1, [])
    require(set(counts) == {(a, b) for a, b in combinations(sorted(masks), 2) if not a & b},
            "disjoint pair without spread")
    print(f"f={f}: {n} spreads, {len(counts)} pairs, {min(counts.values())} to "
          f"{max(counts.values())} extensions, all 37 certificate lines present")


def main():
    seen = []
    for row in sys.stdin:
        if row.startswith("design "):
            _, f, *masks = row.split()
            seen.append(int(f))
            check(int(f), list(map(int, masks)))
        else:
            print(row.strip())
    require(seen == [0, 1], "expected one passing design per pattern")


if __name__ == "__main__":
    main()
