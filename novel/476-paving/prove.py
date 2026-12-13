"""Generate a Lean proof by branching on the 81 possible transversal tests.

The emitted term uses the hypotheses in Rules.lean, classical case splits,
and propositional reasoning. Search heuristics are outside the trust boundary.
"""
from itertools import combinations, permutations, product

R = range(3)
perms = list(permutations(R))
clauses = []
names = {}


def add(name, *row):
    clauses.append((name, row))


def atom(m, x, y, z):
    i = 1 + m*27 + x*9 + y*3 + z
    names[i] = f'P {m} {x} {y} {z}'
    return i


def turn(d, m, x, y, z):
    t = (x, y, z)
    return atom(m, *(t[-d:] + t[:-d]))


for p, q, r in product(perms, repeat=3):
    nums = " ".join(map(str, p + q + r))
    add(f'blocked {nums} (by decide) (by decide) (by decide)',
        *(-atom(m, p[m], q[m], r[m]) for m in R))
for m in R:
    for v in product(R, repeat=3):
        if v[m] == 0:
            y, z = v[(m+1) % 3], v[(m+2) % 3]
            add(f'r.cover {m} {y} {z}', *(turn(m, m, i, y, z) for i in R))
        for j, k in combinations(R, 2):
            d = k if j == 0 and k == 2 else j
            x, y, z = (v[(d+t) % 3] for t in R)
            for a, b in product(R, repeat=2):
                if a == v[j] or b == v[k]:
                    continue
                u, w = (a, b) if d == j else (b, a)
                add(f'r.rect {m} {d} {x} {y} {z} {u} {w} (by decide) (by decide)',
                    turn(d,m,x,y,z), turn(d,m,u,y,z), turn(d,m,x,w,z), -turn(d,m,u,w,z))
for m, d in product(R, repeat=2):
    for x, u in combinations(R, 2):
        for (y, v, _), (z, w, _) in product(perms, repeat=2):
            add(f'r.cross {m} {d} {x} {u} {y} {v} {z} {w} (by decide) (by decide) (by decide)',
                turn(d,m,x,y,z), turn(d,m,u,y,z), turn(d,m,x,v,w), turn(d,m,u,v,w), -turn(d,m,x,y,w))


def hyp(t):
    return ('p' if t > 0 else 'n') + str(abs(t))


def term(c):
    name, row = c
    return name + ' ' + ' '.join(hyp(-t) for t in row)


def prove(known, spaces):
    derived = []
    while True:
        size = len(known)
        scores = [0]*82
        for c in clauses:
            row = c[1]
            if any(t in known for t in row):
                continue
            free = [t for t in row if -t not in known]
            if not free:
                used, lines = {-t for t in row}, [spaces+term(c)]
                break
            if len(free) == 1:
                t = free[0]
                derived.append((t, c))
                known.add(t)
            elif size == len(known):
                for t in free:
                    scores[abs(t)] += 1 << (6-len(free))
        else:
            if size != len(known):
                continue
            i = scores.index(max(scores))
            if i == 0:
                raise ValueError(known)
            left, pos = prove(known | {i}, spaces+'  ')
            if i not in left:
                used, lines = left, pos
                break
            right, neg = prove(known | {-i}, spaces+'  ')
            if -i not in right:
                used, lines = right, neg
                break
            used = (left - {i}) | (right - {-i})
            lines = [spaces+f'Classical.byCases (fun {hyp(i)} : {names[i]} =>'] + pos
            lines += [spaces+f') (fun {hyp(-i)} : ¬ {names[i]} =>'] + neg + [spaces+')']
            break
        break
    for t, c in reversed(derived):
        if t not in used:
            continue
        used.remove(t)
        used.update(-v for v in c[1] if v != t)
        prop = names[abs(t)]
        val = (f'Classical.byContradiction (fun {hyp(-t)} : ¬ {prop} => {term(c)})'
               if t > 0 else f'fun {hyp(-t)} : {prop} => {term(c)}')
        lines.insert(0, spaces + f'have {hyp(t)} := {val};')
    return used, lines


if __name__ == '__main__':
    deps, proof = prove(set(), '  ')
    assert not deps
    print("""import Rules
namespace Paving
set_option maxHeartbeats 16000000
set_option maxRecDepth 16384
theorem unblocked (P : Table) (r : Rules P) (blocked : Blocked P) : False :=""")
    print(*proof, sep='\n')
    print('#print axioms unblocked\nend Paving')
