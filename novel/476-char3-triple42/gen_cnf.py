#!/usr/bin/env python3
"""CNF encoding of "nonconstant triple repartitions <= 6 orbits"
(total valid <= 42, i.e. below the floor-42 conjecture) for bases
I, A, C over F_3.

Variables: A, C entries (two booleans each: is-1, is-2); F_3-valued
minor determinants via shared Laplace recursion with mod-3
add/multiply gates (truth-table Tseitin); det-nonzero booleans for
the 729 selections; valid-orbit booleans for the 7775 nonconstant
label-orbits (representatives pi_0 = id); sequential-counter
cardinality bound.

Symmetry breaking (sound): scaling a column of A or C preserves the
valid count, so the first nonzero entry of each column is normalised
to 1 (never 2).  No det = 1 constraint is imposed: that would
conflict with the column normalisation.  Only det A, det C != 0.

Status: encoding only.  CaDiCaL 1.7.4 returned unknown after 110 s
(unrestricted) and 70 s (A fixed monomial) in prototyping; Z3
unknown after 110 s.  No SAT/UNSAT claim is made.  The checker
validates the encoding by evaluating every clause under the
assignment induced by the extremal certificate (7 nonconstant
orbits, so exactly the cardinality bound must fail).
"""
import itertools
import sys


class Encoding:
    def __init__(self, bound=6):
        self.bound = bound
        self.clauses = []
        self.nvar = 0
        self.val_meaning = {}  # (is1 var, is2 var) -> meaning tuple
        self.A = [[self._entry("A", r, i) for i in range(6)]
                  for r in range(6)]
        self.C = [[self._entry("C", r, i) for i in range(6)]
                  for r in range(6)]
        self._minor_memo = {}
        self.detbool = {}
        self.valid = []        # (var, (sel0, sel1, sel2))
        self.seq_clause_start = None
        self._build()

    def _newvar(self):
        self.nvar += 1
        return self.nvar

    def _valvars(self, meaning):
        x = self._newvar()
        y = self._newvar()
        self.clauses.append([-x, -y])
        self.val_meaning[(x, y)] = meaning
        return (x, y)

    def _entry(self, name, r, i):
        return self._valvars(("entry", name, r, i))

    def _gate(self, op, a, b):
        z = self._valvars(("gate", op, a, b))
        for abits in [(0, 0), (1, 0), (0, 1)]:
            for bbits in [(0, 0), (1, 0), (0, 1)]:
                av = abits[0] + 2 * abits[1]
                bv = bbits[0] + 2 * bbits[1]
                zv = (av + bv) % 3 if op == "add" else (av * bv) % 3
                zbits = (1 if zv == 1 else 0, 1 if zv == 2 else 0)
                for k in range(2):
                    clause = []
                    for var, bit in [(a[0], abits[0]), (a[1], abits[1]),
                                     (b[0], bbits[0]), (b[1], bbits[1])]:
                        clause.append(-var if bit else var)
                    clause.append(z[k] if zbits[k] else -z[k])
                    self.clauses.append(clause)
        return z

    @staticmethod
    def _negval(a):
        return (a[1], a[0])

    def _minor(self, rowmask, colmask, sources):
        """F_3 value vars for det of submatrix rows=rowmask,
        cols=colmask, column sources (1=A, 2=C) aligned to cols."""
        if colmask == 0:
            key = ("const1",)
            if key not in self._minor_memo:
                z = self._valvars(key)
                self.clauses.append([z[0]])
                self.clauses.append([-z[1]])
                self._minor_memo[key] = z
            return self._minor_memo[key]
        key = (rowmask, colmask, sources)
        if key in self._minor_memo:
            return self._minor_memo[key]
        cols = [i for i in range(6) if colmask >> i & 1]
        rows = [r for r in range(6) if rowmask >> r & 1]
        if len(cols) == 1:
            i = cols[0]
            entry = (self.A if sources[0] == 1 else self.C)[rows[0]][i]
            self._minor_memo[key] = entry
            return entry
        i = cols[0]
        src = sources[0]
        terms = []
        for pos, r in enumerate(rows):
            entry = (self.A if src == 1 else self.C)[r][i]
            sub = self._minor(rowmask ^ (1 << r), colmask ^ (1 << i),
                              sources[1:])
            prod = self._gate("mul", entry, sub)
            if pos % 2 == 1:
                prod = self._negval(prod)
            terms.append(prod)
        acc = terms[0]
        for t in terms[1:]:
            acc = self._gate("add", acc, t)
        self._minor_memo[key] = acc
        return acc

    def _build(self):
        # Selection determinants: columns chosen from I are unit
        # vectors; det = subdeterminant on remaining rows/cols
        # (same permutation applied to rows and columns).
        for sel in itertools.product(range(3), repeat=6):
            S = [i for i in range(6) if sel[i] != 0]
            T = [i for i in range(6) if sel[i] == 0]
            rowmask = sum(1 << r for r in range(6) if r not in T)
            colmask = sum(1 << i for i in S)
            sources = tuple(sel[i] for i in S)
            d = self._minor(rowmask, colmask, sources)
            b = self._newvar()
            self.clauses.append([-b, d[0], d[1]])
            self.clauses.append([-d[0], b])
            self.clauses.append([-d[1], b])
            self.detbool[sel] = b
        # Column-scaling symmetry breaking: first nonzero != 2.
        for M in (self.A, self.C):
            for i in range(6):
                for r in range(6):
                    clause = [-M[r][i][1]]
                    for q in range(r):
                        clause += [M[q][i][0], M[q][i][1]]
                    self.clauses.append(clause)
        # det A, det C nonzero.
        self.clauses.append([self.detbool[(1,) * 6]])
        self.clauses.append([self.detbool[(2,) * 6]])
        # Valid nonconstant orbits, representatives pi_0 = id.
        perms = list(itertools.permutations(range(3)))
        for pi in itertools.product(perms, repeat=6):
            if pi[0] != (0, 1, 2):
                continue
            if len(set(pi)) == 1:
                continue
            sels = tuple(tuple(pi[i][k] for i in range(6))
                         for k in range(3))
            v = self._newvar()
            self.clauses.append(
                [-self.detbool[sels[0]], -self.detbool[sels[1]],
                 -self.detbool[sels[2]], v])
            for sel in sels:
                self.clauses.append([-v, self.detbool[sel]])
            self.valid.append((v, sels))
        # Sequential counter: at most `bound` valid orbits.
        self.seq_clause_start = len(self.clauses)
        K = self.bound
        prev = None
        valid_vars = [v for v, _ in self.valid]
        for i, v in enumerate(valid_vars):
            if i == len(valid_vars) - 1:
                if prev is not None:
                    self.clauses.append([-v, -prev[K - 1]])
                break
            cur = [self._newvar() for _ in range(K)]
            if i == 0:
                self.clauses.append([-v, cur[0]])
                for j in range(1, K):
                    self.clauses.append([-cur[j]])
            else:
                self.clauses.append([-v, cur[0]])
                self.clauses.append([-prev[0], cur[0]])
                for j in range(1, K):
                    self.clauses.append([-v, -prev[j - 1], cur[j]])
                    self.clauses.append([-prev[j], cur[j]])
                self.clauses.append([-v, -prev[K - 1]])
            prev = cur
        self.seq_vars_count = self.nvar

    def write_dimacs(self, path):
        with open(path, "w") as f:
            f.write(f"p cnf {self.nvar} {len(self.clauses)}\n")
            for cl in self.clauses:
                f.write(" ".join(map(str, cl)) + " 0\n")


def main(argv):
    bound = int(argv[1]) if len(argv) > 1 else 6
    path = argv[2] if len(argv) > 2 else "/tmp/rota42.cnf"
    enc = Encoding(bound)
    enc.write_dimacs(path)
    print(f"bound {bound}: vars {enc.nvar} clauses {len(enc.clauses)} "
          f"valid orbits {len(enc.valid)} -> {path}")
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv))
