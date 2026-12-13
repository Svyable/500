"""All 12^9 ternary-compatible Latin rules share the Lean obstruction.
Check one instance where every disjoint pair extends to a parallel class.
"""
from collections import Counter
from itertools import combinations, product

COLOUR = (0, 0, 1, 0, 1, 1, 2, 2, 2)
RULE = ((2,2,1), (1,1,1), (1,1,0),
        (2,2,2), (1,2,1), (1,2,0),
        (1,2,0), (1,1,2), (2,2,2))


def check(value):
    if not value:
        raise ArithmeticError("certificate check failed")


def blocks():
    lines = [(3*a, 3*a+1, 3*a+2) for a in range(3)]
    lines += [tuple(3*i+(j+i*k)%3 for i in range(3))
              for k,j in product(range(3),repeat=2)]
    for g in range(3):
        for line in lines:
            yield tuple(9*g+x for x in line)
    fibres = [[i for i in range(9) if COLOUR[i] == a] for a in range(3)]
    for a,b,x,y in product(range(3),repeat=4):
        r,s,t = RULE[3*a+b]
        yield (fibres[a][x], 9+fibres[b][y], 18+fibres[(-a-b)%3][(r*x+s*y+t)%3])


def verify():
    B = list(blocks())
    check(len(B) == 117)
    check(Counter(pair for line in B for pair in combinations(line,2))
          == Counter(combinations(range(27),2)))
    label = [sum(COLOUR[i%9] for i in line)%3 for line in B]
    check(not any(label[36:]))
    for g in range(3):
        internal = range(12*g,12*g+12)
        fibres = [[i for i in internal if label[i] == x] for x in range(3)]
        check(list(map(len,fibres)) == [6,3,3])
        for f in fibres[1:]:
            check(all(set(B[i]) & set(B[j]) for i,j in combinations(f,2)))
        for i in fibres[1]:
            check(sum(len(set(B[i]) & set(B[j])) for j in fibres[2]) == 2)
    masks = [sum(1<<x for x in line) for line in B]
    rows = [[i for i,l in enumerate(B) if x in l] for x in range(27)]
    pairs = {(i,j) for i,j in combinations(range(len(B)),2) if not masks[i]&masks[j]}
    multiplicity = Counter()

    def visit(rem,selected):
        if rem == 0:
            check(len(selected) == 9)
            multiplicity.update(combinations(sorted(selected),2))
            return 1
        first = (rem & -rem).bit_length()-1
        return sum(visit(rem ^ masks[i],selected+[i])
                   for i in rows[first] if rem & masks[i] == masks[i])

    count = visit((1<<27)-1,[])
    check(count == 2323 and len(pairs) == 4680 and set(multiplicity) == pairs)
    print(f"{len(B)} triples, {count} parallel classes, all {len(pairs)} disjoint pairs extend")


def census():
    lines = list(blocks())[:12]
    table = Counter()
    for labels in product(range(3),repeat=9):
        if any(labels.count(c)!=3 for c in range(3)):
            continue
        sums = [sum(labels[i] for i in l)%3 for l in lines]
        counts = tuple(sums.count(c) for c in range(3))
        table[counts] += 1
        if 6 in counts:
            peak = counts.index(6)
            rows = [sums[i:i+3] for i in range(0,12,3)]
            check(rows.count([peak]*3)==1)
            check(sum(sorted(r)==[0,1,2] for r in rows)==3)
    check(table == {(12,0,0):24, (6,3,3):648, (3,6,3):432,
                    (3,3,6):432, (3,9,0):72, (3,0,9):72})
    print(f"{sum(table.values())} balanced colourings, {len(table)} profiles")


if __name__ == "__main__":
    census()
    verify()
