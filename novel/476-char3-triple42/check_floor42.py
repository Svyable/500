#!/usr/bin/env python3
"""Independent checker for the floor-42 lane: exact counts for the
certificate and monomial extremal, plus CNF-encoding validation by
clause evaluation under the certificate-induced assignment.

Labels: computational (exact, deterministic).  Explicit raises so
python3 -O cannot strip the guards.
"""
import itertools
import sys

import gen_cnf


def expect(cond, msg):
    if not cond:
        raise AssertionError(msg)


def parse(s):
    return [[int(ch) for ch in row] for row in s.strip(";").split(";")]


def det3(M):
    A = [row[:] for row in M]
    sign, prev = 1, 1
    for k in range(5):
        piv = next((r for r in range(k, 6) if A[r][k]), None)
        if piv is None:
            return 0
        if piv != k:
            A[k], A[piv] = A[piv], A[k]
            sign = -sign
        for i in range(k + 1, 6):
            for j in range(k + 1, 6):
                A[i][j] = (A[i][j] * A[k][k] - A[i][k] * A[k][j]) // prev
        prev = A[k][k]
    return sign * A[5][5] % 3


def selection_dets(A, C):
    bases = [[[int(i == j) for j in range(6)] for i in range(6)], A, C]
    dets = {}
    for sel in itertools.product(range(3), repeat=6):
        M = [[bases[sel[i]][r][i] for i in range(6)] for r in range(6)]
        dets[sel] = det3(M)
    return dets


def total_valid(A, C):
    dets = selection_dets(A, C)
    cnt = 0
    for s0, d0 in dets.items():
        if not d0:
            continue
        for mask in range(64):
            s1 = tuple((s0[i] + 1 + ((mask >> i) & 1)) % 3
                       for i in range(6))
            s2 = tuple(3 - s0[i] - s1[i] for i in range(6))
            if dets[s1] and dets[s2]:
                cnt += 1
    return cnt


def column_normalise(M):
    """Scale each column so its first nonzero entry is 1."""
    M = [row[:] for row in M]
    for i in range(6):
        for r in range(6):
            if M[r][i]:
                if M[r][i] == 2:
                    for q in range(6):
                        M[q][i] = (2 * M[q][i]) % 3
                break
    return M


def minor_value(A, C, rowmask, colmask, sources):
    cols = [i for i in range(6) if colmask >> i & 1]
    rows = [r for r in range(6) if rowmask >> r & 1]
    if not cols:
        return 1
    total = 0
    for perm in itertools.permutations(rows):
        inv = sum(1 for a in range(len(perm))
                  for b in range(a + 1, len(perm)) if perm[a] > perm[b])
        prod = -1 if inv % 2 else 1
        for j, i in enumerate(cols):
            prod *= (A if sources[j] == 1 else C)[perm[j]][i]
        total += prod
    return total % 3


def evaluate_encoding(enc, A, C):
    """Assignment induced by (A, C); return (unsatisfied clause
    indices, valid orbit count)."""
    dets = selection_dets(A, C)
    assign = {}

    def set_val(valvars, value):
        assign[valvars[0]] = (value == 1)
        assign[valvars[1]] = (value == 2)

    # Values of every F_3-valued variable pair, by meaning.  Gate
    # meanings reference operand pairs; resolve recursively.
    cache = {}

    def value_of(valvars):
        if valvars in cache:
            return cache[valvars]
        if valvars not in enc.val_meaning:
            # Negated F_3 value: is-1/is-2 vars swapped.
            v = (-value_of((valvars[1], valvars[0]))) % 3
            cache[valvars] = v
            return v
        meaning = enc.val_meaning[valvars]
        if meaning[0] == "entry":
            _, name, r, i = meaning
            v = (A if name == "A" else C)[r][i]
        elif meaning[0] == "const1":
            v = 1
        elif meaning[0] == "gate":
            _, op, a, b = meaning
            av, bv = value_of(a), value_of(b)
            v = (av + bv) % 3 if op == "add" else (av * bv) % 3
        else:
            raise AssertionError(f"unknown meaning {meaning}")
        cache[valvars] = v
        return v

    for valvars in enc.val_meaning:
        set_val(valvars, value_of(valvars))
    # Minor values are not separate vars (gate outputs / entries);
    # detbool from selection determinants directly.
    for sel, var in enc.detbool.items():
        assign[var] = dets[sel] != 0
    valid_count = 0
    valid_vars = []
    for var, sels in enc.valid:
        v = all(dets[sel] != 0 for sel in sels)
        assign[var] = v
        valid_vars.append(v)
        valid_count += 1 if v else 0
    # Sequential-counter vars: assign by their standard meaning,
    # s[i][j] = at least j+1 valid among first i+1.  They are the
    # vars created after the valid vars, in order.
    seq_vars = [v for v in range(1, enc.nvar + 1) if v not in assign]
    K = enc.bound
    expect(len(seq_vars) == (len(valid_vars) - 1) * K,
           "sequential counter var count")
    running = 0
    for i in range(len(valid_vars) - 1):
        running += 1 if valid_vars[i] else 0
        for j in range(K):
            assign[seq_vars[i * K + j]] = running >= j + 1
    unsat = []
    for idx, clause in enumerate(enc.clauses):
        if not any(assign[abs(lit)] == (lit > 0) for lit in clause):
            unsat.append(idx)
    return unsat, valid_count


def main():
    certA = parse("100121;202012;211211;000021;000002;001011;")
    certC = parse("002200;200001;101011;220000;020000;220100;")
    expect(det3(certA) != 0 and det3(certC) != 0, "cert invertible")
    expect(total_valid(certA, certC) == 48, "cert total 48")
    print("1. certificate total valid = 48 (nonconstant 42)")

    # Monomial extremal alpha=023451, gamma=130524.
    def perm_mat(p):
        return [[int(r == p[i]) for i in range(6)] for r in range(6)]
    A = perm_mat([0, 2, 3, 4, 5, 1])
    C = perm_mat([1, 3, 0, 5, 2, 4])
    expect(total_valid(A, C) == 48, "monomial extremal total 48")
    print("2. monomial extremal total valid = 48")

    # Singular falsifier: total must drop below 48 (constants lost),
    # so a search scoring it 0 nonconstant is scoring a non-basis.
    Csing = parse("112000;001000;111110;021002;222000;202000;")
    expect(det3(Csing) == 0, "singular trap singular")
    print("3. singular trap detected (det = 0)")

    # CNF encoding validation.
    enc = gen_cnf.Encoding(bound=6)
    expect(enc.nvar == 81518, f"CNF vars {enc.nvar}")
    expect(len(enc.clauses) == 383620, f"CNF clauses {len(enc.clauses)}")
    expect(len(enc.valid) == 7775, "valid orbit vars")
    nA = column_normalise(certA)
    nC = column_normalise(certC)
    expect(total_valid(nA, nC) == 48,
           "column normalisation preserves count")
    unsat, valid_count = evaluate_encoding(enc, nA, nC)
    expect(valid_count == 7,
           f"cert nonconstant orbits {valid_count} != 7")
    non_seq_unsat = [i for i in unsat if i < enc.seq_clause_start]
    expect(not non_seq_unsat,
           f"non-cardinality clauses unsatisfied: {non_seq_unsat[:5]}")
    expect(unsat, "cardinality bound must fail at 7 orbits > 6")
    print(f"4. CNF encoding: {enc.nvar} vars, {len(enc.clauses)} "
          f"clauses; cert assignment satisfies all non-cardinality "
          f"clauses, valid orbits 7 > bound 6 "
          f"({len(unsat)} cardinality clauses unsatisfied)")

    # Falsifier: singular C must violate a non-cardinality clause
    # (det C != 0 unit).
    unsat_sing, _ = evaluate_encoding(enc, nA, column_normalise(Csing))
    expect(any(i < enc.seq_clause_start for i in unsat_sing),
           "singular assignment must fail encoding")
    print("5. singular assignment violates encoding (falsifier)")

    print("ALL FLOOR42 PYTHON CHECKS PASSED")
    return 0


if __name__ == "__main__":
    sys.exit(main())
