"""Generate the untrusted certificates checked by Rotation.verify."""

GENERAL = [4, 8]
BIPARTITE = [4, 8, 16] + list(range(3, 26, 2))


def generate(n, forbidden):
    adj = [set() for _ in range(n)]
    for i in range(n):
        adj[i].add((i + 1) % n)
        adj[i].add((i - 1) % n)

    def banned(x, y):
        # Adding xy closes the exhibited path.
        def search(p):
            if p[-1] == y:
                return p if len(p) in forbidden else None
            if len(p) >= max(forbidden):
                return None
            for v in sorted(adj[p[-1]]):
                if v not in p:
                    result = search(p + [v])
                    if result:
                        return result
        return search([x])

    def dfs():
        seen = set()
        todo = [tuple(range(n))]
        best = None
        while todo:
            p = todo.pop()
            if p in seen:
                continue
            seen.add(p)
            x = p[0]
            if len(adj[x]) < 3:
                choices = {y: banned(x, y) for y in range(n)
                           if y != x and y not in adj[x]}
                cost = sum(t is None for t in choices.values())
                if best is None or cost < best[0]:
                    best = cost, p, choices
                if not cost:
                    break
            for i in range(2, n):
                if p[i] in adj[x]:
                    todo.append(p[:i][::-1] + p[i:])

        if best is None:
            raise ValueError(f"rotation obstruction at {n}: {adj}")
        _, p, children = best
        x = p[0]
        for y in children:
            if children[y] is None:
                adj[x].add(y)
                adj[y].add(x)
                children[y] = dfs()
                adj[x].remove(y)
                adj[y].remove(x)
        return p, children

    return dfs()


def cert(tree):
    if isinstance(tree, list):
        return '.cycle ' + str(tree)
    path, children = tree
    x = path[0]
    markers = [i for i in range(len(path)) if i != x and i not in children]
    assert len(markers) <= 2
    a, b = (markers + [x, x])[:2]
    parts = [cert(children.get(i, [])) for i in range(len(path))]
    return f'.pivot {list(path)} {a} {b} [' + ', '.join(parts) + ']'


if __name__ == "__main__":
    print('''import Rotation
namespace Rotation
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000''')
    for name, bad, end in [('general', GENERAL, 14), ('bip', BIPARTITE, 26)]:
        print(f'def {name} : List Nat := {bad}')
        for k in range(2, end):
            tree = list(range(k)) if k in bad else generate(k, bad)
            print(f'def {name}{k} : Cert := ' + cert(tree))
            print(f'theorem {name}Ok{k} : verify {name} {k} 16 (ring {k}) {name}{k} = true := by decide +kernel')
        print(f'theorem {name}Bound {{n m k}} {{G : Graph n}} (h : Cap G m k {name}) : {end} ≤ k := by')
        print('  have lo := h.span.2.1')
        for k in range(2, end):
            print(f'  by_cases e{k} : k = {k}')
            print(f'  · subst k; exact False.elim (reject h _ _ {name}Ok{k})')
        print('  omega')
    print('end Rotation')
