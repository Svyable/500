"""Generate a hexagon extension tree. Only the Lean verifier is trusted."""
import sys


def generate(cap):
    adj = {i: {(i - 1) % 6, (i + 1) % 6} for i in range(6)}
    counts = [3, 3]

    def blocked(x):
        paths = {}

        def walk(p):
            if len(p) in (4, 8, 16):
                paths.setdefault(p[-1], p)
            if len(p) < 16:
                for j in sorted(adj[p[-1]]):
                    if j not in p and len(adj[j]) > 1:
                        walk(p + [j])
                    elif j not in p and len(p) in (3, 7, 15):
                        paths.setdefault(j, p + [j])

        walk([x])
        return paths

    pieces = []

    def leaf(values):
        code = sum(x << (6*i) for i, x in enumerate(values))
        return f'.stop (digits {len(values)} {code})'

    def dfs():
        best = None
        for x in adj:
            if len(adj[x]) == 3:
                continue
            b = 1 - x % 2
            banned = blocked(x)
            choices = [y for y in range(b, 2 * counts[b], 2)
                       if len(adj[y]) < 3 and y not in adj[x] and y not in banned]
            score = 100 * len(choices) + 50 * len(adj[x]) - 10 * (cap - counts[b]) - x, x
            if best is None or score < best[0]:
                best = score, x, banned, choices
        if best is None:
            raise ValueError(f'completion {adj}')
        _, x, banned, choices = best
        b = 1 - x % 2
        marked = sorted(adj[x])
        if len(marked) == 1:
            marked.append(choices[0] if counts[b] == cap and choices else x)
        kids = []
        for i in range(counts[b] + int(counts[b] < cap)):
            y = 2 * i + b
            if y in marked:
                kids.append('.stop []')
                continue
            fresh = y not in adj
            if not fresh and len(adj[y]) == 3:
                kids.append(leaf([y, x] + sorted(adj[y])))
            elif y in banned:
                kids.append(leaf(banned[y]))
            else:
                if fresh:
                    counts[b] += 1
                    adj[y] = set()
                adj[x].add(y)
                adj[y].add(x)
                kids.append(dfs())
                adj[y].remove(x)
                adj[x].remove(y)
                if fresh:
                    del adj[y]
                    counts[b] -= 1
        tree = f'.split {x} {marked[0]} {marked[1]} [' + ','.join(kids) + ']'

        if len(tree) < 7000 or len(adj) == 6:
            return tree
        mask = sum(1 << (128*i + j) for i in adj for j in adj[i])
        name = f'part{cap}_{len(pieces)}'
        pieces.append(name)
        print(f'def {name}S : State := ⟨{counts[0]},{counts[1]},{mask}⟩')
        print(f'def {name}T : Tree := {tree}')
        print(f'theorem {name} : Blocked {cap} {name}S := certify (by decide) {name}S {3*cap+1} {name}T (by decide +kernel)')
        return f'.sealed {cap} {name}S {name}'

    return dfs()


if __name__ == '__main__':
    n = int(sys.argv[1])
    print('''import Seed
namespace Grow
def digits : Nat → Nat → List Nat
  | 0, _ => []
  | k+1, x => x % 64 :: digits k (x / 64)
set_option maxRecDepth 10000
set_option maxHeartbeats 8000000''')
    print(f'def tree{n} : Tree := ' + generate(n))
    print(f'theorem done{n} : Exhausted {n} := ⟨{3*n+1},tree{n},by decide +kernel⟩')
    print('end Grow')
