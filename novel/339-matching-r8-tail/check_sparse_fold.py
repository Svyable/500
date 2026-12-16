#!/usr/bin/env python3
"""Independent mirror of the sparse-fold section of Verifier.lean.

Sparse fold (point updates, multiplicity) vs dense coefficient sum,
on seeded random row lists plus the Lean controls.  Explicit raises
(not bare assert) so controls survive `python3 -O`.
"""
import random
import sys


def sparse(rows):
    f = {}
    touches = 0
    for terms, w in rows:
        for a, c in terms:
            f[a] = f.get(a, 0) + w * c
            touches += 1
    return f, touches


def dense(rows, e):
    return sum(w * c for terms, w in rows for a, c in terms if a == e)


def bound(rhs, coeffs, E, D):
    return rhs + sum(max(0, D - coeffs(e)) for e in E)


def check(cond, msg):
    if not cond:
        raise SystemExit(f"FAIL: {msg}")


def main():
    # Lean positive / duplicate-support control
    rows = [([(0, 1), (1, -1)], 2), ([(1, 1), (1, 1)], 3)]
    f, touches = sparse(rows)
    check(f == {0: 2, 1: 4}, f"positive control {f}")
    check(touches == 4, "touch count")
    check(dense(rows, 2) == 0, "off-support zero")

    # Falsifier: dropped duplicate term must change the coefficient
    dropped = [([(0, 1), (1, -1)], 2), ([(1, 1)], 3)]
    check(sparse(dropped)[0][1] == 1 != f[1], "dropped-term falsifier")

    # Boundary: hi = lo shift cancels; empty rows; slack at D-1/D/D+1
    check(sparse([([(5, 1), (5, -1)], 7)])[0][5] == 0, "shift cancel")
    check(sparse([])[0] == {}, "empty rows")
    for A, want in [(2047, 1), (2048, 0), (2049, 0)]:
        check(max(0, 2048 - A) == want, f"slack boundary A={A}")

    # Seeded random agreement: sparse = dense pointwise, bounds equal,
    # touches = total terms (sparsity accounting), off-support zero.
    rng = random.Random(20261216)
    for trial in range(300):
        nrows = rng.randrange(0, 40)
        rows = []
        for _ in range(nrows):
            kind = rng.randrange(3)
            if kind == 0:  # shift
                terms = [(rng.randrange(30), 1), (rng.randrange(30), -1)]
            elif kind == 1:  # pair (duplicates allowed)
                terms = [(rng.randrange(30), 1), (rng.randrange(30), 1)]
            else:  # matching
                terms = [(rng.randrange(30), 1) for _ in range(3)]
            rows.append((terms, rng.randrange(0, 50)))
        f, touches = sparse(rows)
        check(touches == sum(len(t) for t, _ in rows), "touches=terms")
        E = list(range(35))
        for e in E:
            check(f.get(e, 0) == dense(rows, e),
                  f"trial {trial} point {e}: {f.get(e,0)} vs {dense(rows,e)}")
        rhs, D = rng.randrange(-100, 100), rng.randrange(0, 3000)
        check(bound(rhs, lambda e: f.get(e, 0), E, D)
              == bound(rhs, lambda e: dense(rows, e), E, D),
              f"trial {trial} bound agreement")
        # Mutation control: flipping one term sign must be detectable
        # whenever that term's contribution is nonzero.
        flat = [(i, j) for i, (t, w) in enumerate(rows)
                for j in range(len(t)) if w != 0]
        if flat:
            i, j = flat[rng.randrange(len(flat))]
            mut = [(list(t), w) for t, w in rows]
            a, c = mut[i][0][j]
            mut[i][0][j] = (a, -c)
            check(sparse(mut)[0].get(a, 0) != f.get(a, 0),
                  f"trial {trial} mutation undetected")

    print("PASS sparse-fold mirror: controls + 300 seeded trials "
          "(sparse=dense, bound agreement, mutation detected)")
    return 0


if __name__ == "__main__":
    sys.exit(main())
