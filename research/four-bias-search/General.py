"""Two-corner feasibility, with direct reconstruction of any witness.

Usage: python General.py N A Z [seconds]
For fixed A,Z ask for support at most N. Only INFEASIBLE rules a case out.
"""

from argparse import ArgumentParser
from ortools.sat.python import cp_model as cp
from Search import U, S, sets


def reconstruct(a, b, t, r, z, q, N):
    c = {(): 0}
    c.update({(i,): 1 for i in U})
    c.update({s: -1 - a[s] for s in a})
    c.update({s: t[s] + sum(a[d] for d in sets(s, 2)) for s in t})
    c.update({s: -q[s] for s in q})
    F = {
        s: sum(c[d] for h in range(5) for d in sets(s, h))
        for l in range(10)
        for s in S(l)
    }

    def opp(s):
        return F[tuple(i for i in U if i not in s)]

    if (
        set(F.values()) != {0, 1}
        or F[()] != 0
        or opp(()) != 0
        or any(F[i,] != 1 or opp((i,)) != 1 - z[i] for i in U)
        or any(F[s] != 1 - a[s] or opp(s) != 1 - b[s] for s in a)
        or any(F[s] != t[s] or opp(s) != r[s] for s in t)
        or sum(q[s] != 0 for s in q) > N
    ):
        raise ValueError("Invalid reconstruction")
    return {s: x for s, x in c.items() if x}


def run(N, A, Z, seconds):
    if not (A >= 0 and Z >= 0 and A + Z <= 3 and N >= 0):
        raise ValueError("Invalid case")
    m = cp.CpModel()
    z = [int(i < Z) for i in U]

    def bits(k):
        return {s: m.new_bool_var("") for s in S(k)}

    a, b, t, r, u = bits(2), bits(2), bits(3), bits(3), bits(4)
    q = {s: m.new_int_var(-3, 2 + A, "") for s in S(4)}

    def sub(c, s):
        return sum(c[d] for d in sets(s, len(next(iter(c)))))

    def up(c, s):
        return sum(x for d, x in c.items() if set(s) <= set(d))

    def row(c, i):
        return sum(x for d, x in c.items() if i in d)

    m.add(sum(a.values()) == A)
    m.add(sum(b.values()) == A + 5 * Z)
    m.add(sum(u.values()) <= N)
    m.add(sum(q.values()) == 27 + A - Z)
    for s in q:
        m.add(q[s] == 0).only_enforce_if(~u[s])
        m.add(q[s] != 0).only_enforce_if(u[s])
        m.add_linear_constraint(sub(t, s) + sub(a, s) - q[s], 2, 3)
        m.add_linear_constraint(
            sub(r, s) + sub(b, s) - sum(z[i] for i in s) - q[s], 2, 3
        )
    v = {}
    for s in t:
        left = t[s] + sub(a, s)
        right = r[s] + sub(b, s) - sum(z[i] for i in s)
        m.add(up(q, s) == left + right)
        v[s] = left - right
    for i, j in a:
        m.add(up(v, (i, j)) == 2 * (a[i, j] - b[i, j] + z[i] + z[j]))
    for i in U:
        m.add(row(q, i) == 12 + row(a, i) + row(b, i) - 5 * z[i] - Z)

    def key(i):
        return 1000 * row(a, i) + 100 * row(b, i) + row(u, i)

    for i in range(8):
        if z[i] == z[i + 1]:
            m.add(key(i) <= key(i + 1))
    solver = cp.CpSolver()
    solver.parameters.max_time_in_seconds = seconds
    solver.parameters.num_search_workers = 1
    status = solver.solve(m)
    print(N, A, Z, solver.status_name(status), flush=True)
    if status in (cp.OPTIMAL, cp.FEASIBLE):

        def values(c):
            return {s: solver.value(x) for s, x in c.items()}

        print(reconstruct(values(a), values(b), values(t), values(r), z, values(q), N))
    elif status != cp.INFEASIBLE:
        return 2
    return 0


if __name__ == "__main__":
    p = ArgumentParser(description=__doc__)
    for name in ("N", "A", "Z"):
        p.add_argument(name, type=int)
    p.add_argument("seconds", type=float, nargs="?", default=60)
    raise SystemExit(run(**vars(p.parse_args())))
