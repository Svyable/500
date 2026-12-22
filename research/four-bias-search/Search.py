"""Finite experiment at 21 or 22 quartics. Requires ortools==9.15.6755.
See Search.md for coverage. No input to the Lean development.
"""

from ortools.sat.python import cp_model as cp
import itertools as it, sys, time

U = range(9)
sets = lambda a, k: list(it.combinations(a, k))
S = lambda k: sets(U, k)


def solve(m, label, control=False):
    start = time.monotonic()
    solver = cp.CpSolver()
    solver.parameters.num_search_workers = 1
    status = solver.solve(m)
    print(
        label,
        solver.status_name(status),
        round(time.monotonic() - start, 3),
        solver.num_branches,
        flush=True,
    )
    if control:
        if status not in (cp.FEASIBLE, cp.OPTIMAL):
            raise RuntimeError("Lost NAE example")
    elif status != cp.INFEASIBLE:
        raise RuntimeError("Case not excluded")


def positive(N, A, Z, k, control=False, part=None):
    m = cp.CpModel()
    B = lambda name, k: {s: m.new_bool_var(name + str(s)) for s in S(k)}
    a, b, t, r, u = B("a", 2), B("b", 2), B("t", 3), B("r", 3), B("u", 4)
    z = [int(i < Z) for i in U]
    sub = lambda c, s: sum(c[l] for l in sets(s, len(next(iter(c)))))
    row = lambda c, i: sum(c[l] for l in c if i in l)
    up = lambda c, s: sum(c[l] for l in c if set(s) <= set(l))
    C = N - 18 - 2 * A - (A + Z) * (A + Z - 1) // 2
    loss = []

    def charge(expr, typ):
        v = m.new_int_var(-3, 4, "")
        m.add(v == expr)
        l = m.new_int_var(0, C, "")
        f = lambda n: [
            n * (n + 1) // 2,
            n * (n - 1) // 2,
            (n - 1) * (n - 2) // 2 if n else 0,
        ][typ]
        m.add_allowed_assignments(
            [v, l], [(n, f(n)) for n in range(-3, 5) if f(n) <= C]
        )
        loss.append(l)
        return v

    m.add(sum(a.values()) == A)
    m.add(sum(b.values()) == A + 5 * Z)
    m.add(sum(u.values()) <= N)
    q = {
        s: m.new_int_var(-1 if C >= 3 else 0, 2 + min(2, A), "q" + str(s)) for s in S(4)
    }
    m.add(sum(q.values()) == 27 + A - Z)
    for s in q:
        m.add(q[s] == 0).only_enforce_if(~u[s])
        m.add(q[s] != 0).only_enforce_if(u[s])
        charge(q[s], 2)
        m.add_linear_constraint(sub(t, s) + sub(a, s) - q[s], 2, 3)
        m.add_linear_constraint(
            sub(r, s) + sub(b, s) - sum(z[i] for i in s) - q[s], 2, 3
        )
        if C <= 2:
            for l in sets(set(U) - set(s), 4):
                m.add(u[s] + u[l] <= 1)
    v = {}
    for s in t:
        m.add(up(q, s) == t[s] + r[s] + sub(a, s) + sub(b, s) - sum(z[i] for i in s))
        v[s] = charge(t[s] - r[s] + sub(a, s) - sub(b, s) + sum(z[i] for i in s), 1)
    for i in U:
        m.add(row(q, i) == 12 + row(a, i) + row(b, i) - 5 * z[i] - Z)
        charge(row(b, i) - row(a, i) - 3 * z[i] - Z, 0)
    for s in a:
        i, j = s
        m.add(up(v, s) == 2 * (a[s] - b[s] + z[i] + z[j]))
        charge(4 + 2 * (a[s] + b[s] - z[i] - z[j]) - up(q, s), 0)
    m.add(sum(loss) <= C)

    E = tuple(range(k)) + tuple(range(Z, Z + 4 - k))
    if 27 + A - Z > N:
        m.add(q[E] >= 2)
    absval = {}
    for T in v:
        av = m.new_int_var(0, 3, "")
        m.add_abs_equality(av, v[T])
        absval[T] = av
    active = []
    for i in U:
        av = m.new_int_var(0, 4, "")
        m.add_abs_equality(av, row(b, i) - row(a, i) - 3 * z[i] - Z)
        x = m.new_bool_var("")
        active.append(x)
        if z[i]:
            m.add(x == 1)
        m.add(row(absval, i) + av >= 4 * x)
        m.add(row(absval, i) + av <= 24 * x)
    m.add(sum(active) * 4 <= 8 * Z + 6 * C)
    for i in range(Z):
        for T in S(3):
            if i in T:
                continue
            m.add(t[T] + sub(a, T) == q[tuple(sorted(T + (i,)))]).only_enforce_if(
                [~active[j] for j in T]
            )
        for T in S(2):
            if i in T:
                continue
            m.add(t[tuple(sorted(T + (i,)))] == 1).only_enforce_if(
                [~active[j] for j in T]
            )
    if part is not None:
        m.add(sum(active[i] for i in E) == part)
    for i in range(8):
        if z[i] == z[i + 1] and ((i in E) == (i + 1 in E)):

            def code(j):
                return (
                    200 * active[j]
                    + 20 * row(a, j)
                    + row(b, j)
                    + (10 * b[0, j] if part is not None and j != 0 else 0)
                )

            m.add(code(i) <= code(i + 1))
    if Z == 0 and C <= 3:
        for s in v:
            m.add(v[s] == 0)
    if C >= 3:
        for s in q:
            m.add(q[s] >= 0)
        for s in q:
            for l in sets(set(U) - set(s), 4):
                m.add(u[s] + u[l] <= 1)

    if control:

        def nae(bits):
            return int(len(set(bits)) > 1)

        def f(s):
            return nae([nae([int(3 * i + j in s) for j in range(3)]) for i in range(3)])

        for T in t:
            m.add(t[T] == f(T))
        for T in q:
            coeff = sum(
                (-1) ** (l + 1) * sum(f(B) for B in sets(T, l)) for l in range(5)
            )
            m.add(q[T] == coeff)
    label = ("positive", N, A, Z, k)
    solve(m, label if part is None else (*label, part), control)


def negative(N, k):
    m = cp.CpModel()
    X = tuple(range(4))
    t = {a: m.new_bool_var("t" + str(a)) for a in S(3)}
    q = {a: m.new_int_var(-2, 2, "q" + str(a)) for a in S(4)}
    u = {a: m.new_bool_var("u" + str(a)) for a in S(4)}
    d = {a: m.new_bool_var("d" + str(a)) for a in S(4)}

    neg = {X: -1}
    for a in q:
        if a in neg:
            m.add(q[a] == neg[a])
            m.add(u[a] == 0)
            m.add(d[a] == 0)
        else:
            m.add(q[a] == u[a] + d[a])
            m.add(d[a] <= u[a])
        m.add_linear_constraint(sum(t[b] for b in sets(a, 3)) - q[a], 2, 3)
    for i in U:
        T = set(U) - {i}
        pos = []
        anti = []
        for a in sets(T, 4):
            b = tuple(sorted(T - set(a)))
            if b < a:
                continue
            if a in neg or b in neg:
                if a in neg:
                    anti.append(-neg[a] * q[b])
                else:
                    anti.append(-neg[b] * q[a])
                continue
            if all(i in g for g in neg):
                m.add(u[a] + u[b] <= 1)
            else:
                val = m.new_int_var(0, 4, "")
                m.add_multiplication_equality(val, [q[a], q[b]])
                pos.append(val)
        m.add(sum(pos) == sum(anti))
    for a in t:
        m.add(sum(q[b] for b in q if set(a) <= set(b)) == 2 * t[a])
    for i in U:
        m.add(sum(q[b] for b in q if i in b) == 12)
    m.add(sum(u.values()) <= N - len(neg))
    m.add(q[tuple(range(4 - k, 8 - k))] == 2)
    solve(m, ("negative", N, k))


if __name__ == "__main__":
    N = int(sys.argv[1]) if len(sys.argv) > 1 else 21
    if N not in (21, 22):
        raise ValueError("Only 21 and 22 are covered")
    positive(27, 0, 0, 0, True)
    for A in range(4):
        for Z in range(4 - A):
            if 18 + 2 * A + (A + Z) * (A + Z - 1) // 2 > N:
                continue
            for k in range(Z + 1):
                if N == 22 and Z == 1 and not A and k == 0:
                    for part in range(k, 5):
                        positive(N, A, Z, k, part=part)
                else:
                    positive(N, A, Z, k)
    for k in range(4):
        negative(N, k)
    print("All enumerated cases excluded.")
