"""Rebuild all required target orbits independently of the search tree."""
from itertools import accumulate
from sys import stdin, argv

def partitions(n, minimum=1):
    if n == 0:
        yield ()
    for a in range(minimum, n + 1):
        for tail in partitions(n - a, a):
            yield tail + (a,)

required = set()
graphs = 0
for n in range(3, int(argv[1]) + 1):
    for lengths in partitions(n):
        if len(lengths) < 3 or sorted(x for x in lengths if x != 1) == [3]:
            continue
        graphs += 1
        required.add((lengths, 0))
        for length in set(lengths):
            start = sum(x for x in lengths if x > length)
            for depth in range(1, length + 1):
                required.add((lengths, start + depth))

count = len(required)
for line in stdin:
    if not line.startswith('W '):
        continue
    k, *data = map(int, line.split()[1:])
    lengths, target, labels = tuple(data[:k]), data[k], data[k+1:]
    required.remove((lengths, target))
    n = sum(lengths)
    if sorted(labels) != list(range(n+1)) or labels[target] != 0:
        raise ValueError(line)
    weights = []
    for end, length in zip(accumulate(lengths), lengths):
        leg = [labels[0]] + labels[end-length+1:end+1]
        weights.extend(abs(x-y) for x,y in zip(leg, leg[1:]))
    if sorted(weights) != list(range(1, n+1)):
        raise ValueError(line)
if required:
    raise ValueError((len(required), next(iter(required))))
print(f'Checked {count} witnesses for {graphs} leg multisets through {argv[1]} edges.')
