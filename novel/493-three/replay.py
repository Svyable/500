"""Independent exhaustive check with sets, assignments and visible prefixes."""
from itertools import permutations, product
from collections import defaultdict
from fractions import Fraction

labels = frozenset(range(3))
orders = list(permutations(labels))
sets = [frozenset(i for i in labels if (1 << i) & x) for x in range(8)]

def policy(seq, priority, use_fresh=True):
    free = labels
    for i, row in enumerate(seq):
        available = free & row
        if available:
            if i == 1 and use_fresh:
                available = (available - seq[0]) or available
            choice = next(x for x in priority if x in available)
            free = free - {choice}
    return 3 - len(free)

def opt(graph):
    return max(sum(x in row for x, row in zip(p, graph)) for p in orders)

def total(graph, fresh):
    return sum(policy(seq, p, fresh) for seq in permutations(graph) for p in orders)

def bayes(worlds, free):
    if not worlds[0]:
        return 0
    groups = defaultdict(list)
    for w in worlds:
        groups[w[0]].append(w[1:])
    score = 0
    for row, tails in groups.items():
        values = [bayes(tails, free)]
        for x in row & free:
            values.append(len(tails) + bayes(tails, free - {x}))
        score += max(values)
    return score

graphs = list(product(sets, repeat=3))
assert len(graphs) == 512
for fresh in [True, False]:
    ratio = min(Fraction(total(g, fresh), 36*opt(g)) for g in graphs if opt(g))
    print("fresh", fresh, ratio)
    if fresh:
        assert ratio == Fraction(5,6)
    else:
        assert ratio < Fraction(5,6)
hard = [(frozenset([a]), frozenset([a,b]), labels) for a,b,c in orders]
assert all(opt(g)==3 and total(g, True)==90 for g in hard)
worlds = [w for g in hard for w in permutations(g)]
assert len(worlds)==36 and bayes(worlds, labels)==90
print("hidden score 90/108")

for k, guarantee in [(1,36),(2,63),(3,90)]:
    relevant = [g for g in graphs if opt(g)==k]
    worst = min(total(g,True) for g in relevant)
    if k == 1:
        support = [(sets[0],sets[0],row) for row in sets[1:7]]
    elif k == 2:
        support = [(sets[0],a,b) for a,b,_ in hard]
    else:
        support = hard
    assert all(opt(g)==k for g in support)
    upper = bayes([w for g in support for w in permutations(g)], labels)
    print(k, len(relevant), worst, upper, Fraction(upper,36*k))
    assert worst == upper == guarantee

# Check that relabeling really reduces all 512 graphs to the printed table.
from pathlib import Path
import re

def representative(graph):
    return min("".join(sorted(str(sum(1 << p[i] for i in row)) for row in graph))
               for p in orders)

text = Path(__file__).with_name("README.md").read_text()
printed = {}
for line in text.splitlines():
    if re.match(r"^\| [0123] \| \d+ \| `", line):
        _, k, s, names, _ = line.split("|")
        for name in re.findall(r"`([0-7]{3})`", names):
            assert name not in printed
            printed[name] = int(k), int(s)
assert len(printed) == 36
assert set(map(representative, graphs)) == set(printed)
assert all(printed[representative(g)] == (opt(g), total(g, True)) for g in graphs)
print("All 36 printed representatives agree with all 512 labeled graphs")
