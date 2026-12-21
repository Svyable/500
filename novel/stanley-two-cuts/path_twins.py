"""Independent checks using actual edge deletions in unordered rooted trees."""
from collections import Counter
from itertools import combinations, product


def node(*children):
    return tuple(sorted(children))


def seed(bit):
    return node(node(node())) if bit else node(node(), node())


def gadget(bit):
    a, b = seed(0), seed(1)
    if bit:
        return node(node(a, b), node(a, b))
    return node(node(a, a), node(b, b))


def build(code):
    a, b = seed(0), seed(1)
    for x in reversed(code):
        a, b = node(gadget(x // 2), a), node(gadget(x % 2), b)
    return node(a, b)


def unpack(tree):
    # Preorder identifiers. Every subtree is a contiguous interval.
    parents, sizes, children = [], [], []

    def visit(t, parent):
        i = len(parents)
        parents.append(parent)
        sizes.append(1)
        children.append([])
        for child in t:
            j = visit(child, i)
            children[i].append(j)
            sizes[i] += sizes[j]
        return i

    visit(tree, -1)
    assert all(2*s < len(parents) for s in sizes[1:])
    assert all(len(c) <= 2 for c in children)
    words = []
    for i, cs in enumerate(children):
        label = (sizes[i], *sorted([sizes[j] for j in cs] + [0]*(2-len(cs))))
        words.append((words[parents[i]] if i else ()) + (label,))
    return sizes, Counter(words)


def deck(sizes, k):
    out = Counter()
    for cut in combinations(range(1, len(sizes)), k):
        roots = (0,) + cut
        parts = [sizes[i] for i in roots]
        for j in range(1, k+1):
            i = j-1
            while roots[i] + sizes[roots[i]] <= roots[j]:
                i -= 1
            parts[i] -= sizes[roots[j]]
        out[tuple(sorted(parts))] += 1
    return out


for k in range(5):
    seen = set()
    for code in product(range(4), repeat=k):
        t = build(code)
        assert t not in seen
        seen.add(t)
        s, words = unpack(t)
        assert len(s) == 32*k+7
        if len(seen) == 1:
            target = words, deck(s, 1), deck(s, 2)
        assert words == target[0]
        assert deck(s, 1) == target[1] and deck(s, 2) == target[2]
    assert len(seen) == 4**k
    print(k, len(seen), len(s), flush=True)

a, b = [deck(unpack(build([i]))[0], 3) for i in (0, 1)]
assert (a-b)[2,2,3,32] == 1
print("Three cuts distinguish the order-39 controls.")
