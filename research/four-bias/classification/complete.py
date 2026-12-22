from itertools import combinations as C
from collections import Counter
from ortools.sat.python import cp_model as cp
import time, sys

U = range(8)
P, T, D = (list(C(U, k)) for k in (2, 3, 4))
sub = lambda f, s: sum(f[a] for a in C(s, len(next(iter(f)))))
up = lambda f, s: sum(f[a] for a in f if all(i in a for i in s))


def info(line):
    g, h, L = line.split()
    M = dict(zip(P, map(int, g)))
    H = {a: int(j) - 1 for a, j in zip(T, h)}
    u = sum(M.values()) - 18
    v = {a: 2 * M[a] - up(H, a) for a in P}
    w = {i: up(v, [i]) // 2 for i in U}
    p = {i: 4 - up(M, [i]) - w[i] for i in U}
    Y = lambda x: x * (x + 1) // 2
    c1 = Y(u)
    c2 = sum(map(Y, p.values()))
    c3 = sum(Y(-x) for x in v.values())
    c4 = sum(Y(x - 2) for x in H.values() if x)
    c = c1 + c2 + c3 + c4
    l = 12 * c1 + 6 * c2 + 4 * c3 + 3 * c4
    valid = []
    for A in range(sum(x == 2 for x in M.values()), 4):
        for Z in range(sum(x == 1 for x in w.values()), 4 - A):
            C0 = 9 - 2 * A - (A + Z) * (A + Z - 1) // 2
            if (
                l * (9 - 2 * A - Z) > 12 * C0
                or c > C0
                or sum(x == -1 for x in w.values()) > Z + u
            ):
                continue
            valid.append((A, Z, C0 - c))
    return M, H, u, v, w, p, c, l, valid


def extend(line, case=None, marked=None):
    M, H, u, v, w, p, c, l, valid = info(line)
    if not valid:
        raise RuntimeError("empty budget")
    m = cp.CpModel()
    bits = lambda sets: {s: m.new_bool_var("") for s in sets}
    a, b, t, r, z, mask = map(bits, [P, P, T, T, U, D])
    A = sum(a.values())
    Z = sum(z.values())
    if case is not None:
        m.add(A == case[0])
        m.add(Z == case[1])
    if marked is not None:
        m.add(z[marked] == 1)
    m.add(sum(b.values()) == A + 4 * Z - u)
    pair = m.new_int_var(0, 3, "")
    sg = m.new_int_var(0, 3, "")
    m.add(pair == A)
    m.add(sg == Z)
    m.add_allowed_assignments([pair, sg], [(aa, zz) for aa, zz, _ in valid])
    for i in U:
        if w[i]:
            m.add(z[i] == (w[i] > 0))
    tm = {}
    rm = {}
    for s in P:
        i, j = s
        tm[s] = M[s] - a[s]
        rm[s] = M[s] - v[s] + w[i] + w[j] - a[s] - b[s]
        for val in (tm[s], rm[s]):
            m.add_linear_constraint(val, 0, 1)
    q = {s: m.new_int_var(-2, 4, "") for s in D}
    m.add(sum(mask.values()) + sum(bool(x) for x in H.values()) <= 27)
    m.add(sum(q.values()) == 15 + A - Z - u)
    for s in D:
        m.add(q[s] != 0).only_enforce_if(mask[s])
        m.add(q[s] == 0).only_enforce_if(~mask[s])
        m.add_linear_constraint(sub(t, s) + sub(a, s) - q[s], 2, 3)
        m.add_linear_constraint(
            sub(r, s) + sub(b, s) - sum(z[i] for i in s) - q[s], 2, 3
        )
    V = {}
    for s in T:
        left = t[s] + sub(a, s)
        right = r[s] + sub(b, s) - sum(z[i] for i in s)
        V[s] = left - right
        m.add(up(q, s) + H[s] == left + right)
        m.add_linear_constraint(left + sub(tm, s) - H[s], 2, 3)
        m.add_linear_constraint(
            right + sub(rm, s) + sum(z[i] - w[i] for i in s) - H[s], 2, 3
        )
    for i, j in P:
        m.add(up(V, [i, j]) + v[i, j] == 2 * (a[i, j] - b[i, j] + z[i] + z[j]))
    for i in U:
        m.add(
            up(q, [i]) + up(H, [i])
            == 12 + up(a, [i]) + up(b, [i]) - 4 * z[i] - w[i] - Z
        )
        m.add(
            sum(
                x * q[tuple(j for j in U if j != i and j not in s)]
                for s, x in H.items()
                if x and i not in s
            )
            == 0
        )
    s = cp.CpSolver()
    s.parameters.num_search_workers = 1
    s.parameters.enumerate_all_solutions = True

    class W(cp.CpSolverSolutionCallback):
        def __init__(self):
            super().__init__()
            self.res = []

        def on_solution_callback(self):
            self.res.append(
                (
                    [i for i in U if self.value(z[i])],
                    [[self.value(f[a]) for a in f] for f in [a, b, t, r, q]],
                )
            )

    res = W()
    status = s.solve(m, res)
    return s.status_name(status), s.wall_time, res.res


def solve(item):
    n, line = item
    valid = info(line)[-1]
    cases = [(None, None)]
    # The highest branching inactive link can be partitioned by A, Z.
    if line.split()[:2] == [
        "1010011110110011101101111001",
        "12112111111111211111211221121111111111112211112121111121",
    ]:
        cases = [
            ((a, z), i)
            for a, z, c in valid
            for i in (U if (a, z) == (0, 1) else [None])
        ]
    results = []
    total = 0
    for case, i in cases:
        status, secs, res = extend(line, case, i)
        if (status, len(res) > 0) not in [("OPTIMAL", True), ("INFEASIBLE", False)]:
            raise RuntimeError((n, case, i, status))
        total += secs
        results += res
    return n, ("OPTIMAL" if results else "INFEASIBLE"), round(total, 4), results


if __name__ == "__main__":
    from multiprocessing import Pool

    with Pool(int(sys.argv[1])) as pool:
        for x in pool.imap_unordered(solve, enumerate(open("stars"))):
            print(*x, flush=True)
