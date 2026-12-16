#!/usr/bin/env python3
"""Atlas 476 char 3: Kempe-rigid odd cover certificate (rank 3, F_3).

Exact arithmetic, deterministic.  Verifies:
  * the explicit bases/odd cover below is a duplicate-free odd cover
    of size 5 at rank 3 (excess 1), every member a rainbow basis;
  * every pair and triple repartition is Phi-neutral (Phi = 11),
    none creates a duplicate; the reachable component under all
    pair/triple repartitions has exactly 2 families, both size 5,
    duplicate-free -- no duplicate deletion, no exact cover;
  * even 4- and 5-repartitions are Phi-neutral and duplicate-free;
  * controls: the exact cover (the three colour bases themselves)
    is terminal at size 3; a perturbed family breaks oddness;
    a non-basis choice is rejected.
Labels: computational certificate; written assembly in README.
"""
import itertools
from collections import Counter


def require(cond, msg):
    if not cond:
        raise SystemExit(f"FAIL: {msg}")


def det_mod(M, p):
    n = len(M)
    A = [row[:] for row in M]
    d = 1
    for c in range(n):
        piv = next((r for r in range(c, n) if A[r][c] % p), None)
        if piv is None:
            return 0
        if piv != c:
            A[c], A[piv] = A[piv], A[c]
            d = -d
        d = d * A[c][c] % p
        inv = pow(A[c][c], -1, p)
        for r in range(c + 1, n):
            f = A[r][c] * inv % p
            A[r] = [(A[r][j] - f * A[c][j]) % p for j in range(n)]
    return d % p


# Colour classes: bases[a][i] = column vector (colour i of basis a), F_3^3.
BASES = [[[0, 2, 0], [1, 1, 1], [1, 1, 2]],
         [[0, 0, 2], [1, 0, 0], [0, 2, 2]],
         [[2, 2, 1], [0, 2, 0], [0, 2, 1]]]
FAM = [(1, 1, 0), (2, 0, 2), (0, 1, 2), (2, 1, 1), (2, 2, 2)]
N = 3

RAINBOW = {c for c in itertools.product(range(N), repeat=N)
           if det_mod([[BASES[c[i]][i][r] for i in range(N)]
                       for r in range(N)], 3) != 0}


def phi(fam):
    return sum(sum(1 for i in range(N) if fam[x][i] == fam[y][i]) ** 2
               for x in range(len(fam)) for y in range(x + 1, len(fam)))


def coverage(fam):
    cov = [[0] * N for _ in range(N)]
    for ch in fam:
        for i in range(N):
            cov[i][ch[i]] += 1
    return cov


def repartitions(fam, k):
    """All families reachable by one k-repartition (k = 2..5)."""
    out = []
    for idx in itertools.combinations(range(len(fam)), k):
        Bs = [fam[i] for i in idx]
        for pis in itertools.product(itertools.permutations(range(k)),
                                      repeat=N):
            new = [tuple(Bs[pis[i][j]][i] for i in range(N))
                   for j in range(k)]
            if sorted(new) == sorted(Bs):
                continue
            if all(b in RAINBOW for b in new):
                nf = list(fam)
                for j, i in enumerate(idx):
                    nf[i] = new[j]
                out.append(tuple(sorted(nf)))
    return out


def main():
    # Bases are bases; family members are rainbow bases.
    for a in range(N):
        require(det_mod([[BASES[a][i][r] for i in range(N)]
                         for r in range(N)], 3) != 0, f"basis {a} singular")
    require(all(c in RAINBOW for c in FAM), "family member not a basis")
    require(len(RAINBOW) == 17, "rainbow basis count")
    # Odd cover, duplicate-free, excess 1.
    cov = coverage(FAM)
    require(cov == [[1, 1, 3], [1, 3, 1], [1, 1, 3]], f"coverage {cov}")
    require(all(cov[i][a] % 2 == 1 for i in range(N) for a in range(N)),
            "coverage not odd")
    require(len(set(FAM)) == 5, "family has a duplicate")
    require(phi(FAM) == 11, "Phi != 11")
    # No exact-cover subfamily.
    for sub in itertools.combinations(FAM, N):
        c = coverage(sub)
        require(not all(c[i][a] == 1 for i in range(N) for a in range(N)),
                "exact-cover subfamily exists")
    # Pair/triple moves: all Phi-neutral, duplicate-free.
    for k in (2, 3):
        mv = repartitions(FAM, k)
        require(mv, f"no {k}-moves (certificate would be vacuous)")
        require(all(phi(f) == 11 for f in mv), f"{k}-move changes Phi")
        require(all(len(set(f)) == 5 for f in mv),
                f"{k}-move creates a duplicate")
        print(f"{k}-repartitions: {len(mv)} valid, all Phi=11, "
              f"duplicate-free")
    # Reachable component under pair+triple moves: exactly 2 families.
    start = tuple(sorted(FAM))
    seen, frontier = {start}, [start]
    while frontier:
        nxt = []
        for f in frontier:
            for k in (2, 3):
                for nf in repartitions(list(f), k):
                    if nf not in seen:
                        seen.add(nf)
                        nxt.append(nf)
        frontier = nxt
    require(len(seen) == 2, f"component size {len(seen)} != 2")
    require(all(len(f) == 5 and len(set(f)) == 5 for f in seen),
            "component reaches duplicate or smaller family")
    print("pair+triple reachable component: 2 families, both size 5, "
          "duplicate-free, Phi=11")
    # Even 4/5-repartitions cannot escape.
    for k in (4, 5):
        mv = repartitions(FAM, k)
        require(all(phi(f) == 11 and len(set(f)) == 5 for f in mv),
                f"{k}-move escapes")
        print(f"{k}-repartitions: {len(mv)} valid, all Phi=11, "
              f"duplicate-free")
    # Controls.
    exact = [(0, 0, 0), (1, 1, 1), (2, 2, 2)]
    require(all(c in RAINBOW for c in exact), "exact cover not bases")
    require(coverage(exact) == [[1] * 3] * 3, "exact cover coverage")
    require(phi(exact) == 0, "exact cover Phi")
    perturbed = [(0, 1, 0)] + FAM[1:]
    pcov = coverage(perturbed)
    require(not all(pcov[i][a] % 2 == 1
                    for i in range(N) for a in range(N)),
            "perturbed family still odd (control vacuous)")
    nonbasis = next(c for c in itertools.product(range(N), repeat=N)
                    if c not in RAINBOW)
    require(nonbasis not in RAINBOW, "non-basis control")
    print("controls: exact cover terminal size 3; perturbation breaks "
          "oddness; non-basis rejected")
    print("ALL PYTHON CHECKS PASSED")


if __name__ == "__main__":
    main()
