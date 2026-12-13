"""Exact checker: first-three-coordinate pattern LP at (r,n,s)=(8,25,3).

Verifies, in exact integers (dual weights scaled by D=2), that every
fractional pattern x_e = f(e0,e1,e2) satisfying
  (S) monotonicity in each head coordinate,
  (P) canonical pair rows x_e + x_c <= 1 (aggregated by heads),
  (M) matching rows x_a + x_b + x_c <= 2 for three pairwise disjoint
      edges (aggregated by heads, filler existence by nested Hall),
  0 <= f <= 1,
has sum_e x_e <= 591261 = C(25,8) - C(23,8), the 2-star bound.
The star pattern f=1 iff e0<=1 attains it.  This certifies the pattern
relaxation only; it does NOT prove f(25;8,3) <= 591261 for arbitrary
families, and no such claim is made.

Run: python3 -O check_pattern.py   (explicit guards, no bare asserts)
"""
import itertools, json, math, os, sys
from fractions import Fraction

R, N, TARGET = 8, 25, 591261

def check(cond, msg):
    if not cond:
        raise ArithmeticError(msg)

PATS = [p for p in itertools.combinations(range(N), 3) if p[2] <= 19]
IDX = {p: i for i, p in enumerate(PATS)}
CNT = [math.comb(N - 1 - p[2], 5) for p in PATS]

_PAIR_HEADS=None
def valid_pair_heads():
    global _PAIR_HEADS
    if _PAIR_HEADS is not None:
        return _PAIR_HEADS
    """Heads of canonical pair rows (beta, c), beta from complement of c."""
    tau = tuple(3 * i + 2 for i in range(R))
    seen = set()
    for c in itertools.combinations(range(N), R):
        if all(c[i] >= tau[i] for i in range(R)):
            continue
        cs = set(c)
        comp = [x for x in range(N) if x not in cs]
        beta = tuple(comp[2 * i + 1] for i in range(R))
        if all(beta[i] >= tau[i] for i in range(R)):
            continue
        seen.add(tuple(sorted([beta[:3], c[:3]])))
    _PAIR_HEADS=seen
    return seen

def filler_ok(heads):
    """Three disjoint head triples extend to three disjoint 8-sets iff
    nested-Hall counts hold for the sorted third coordinates."""
    flat = [v for p in heads for v in p]
    if len(set(flat)) < 9:
        return False
    cs = sorted(p[2] for p in heads)
    S = set(flat)
    for k, need in ((2, 5), (1, 10), (0, 15)):
        rem = (N - 1 - cs[k]) - sum(1 for s in S if s > cs[k])
        if rem < need:
            return False
    return True

def verify(cert, target=TARGET):
    """cert: dict with rows [{kind, pats, w2}] w2 = 2*dual weight (int>=0).
    Returns exact dual objective; raises on any invalid row."""
    pair_heads = valid_pair_heads()
    # scaled dual: A^T (2w) <= 2*cnt componentwise; objective
    # sum rhs*(2w) + sum (2*cnt - A^T(2w))  ==  2*target
    lhs = [0] * len(PATS)
    rhs_total = 0
    for row in cert["rows"]:
        kind, pats, w2 = row["kind"], [tuple(p) for p in row["pats"]], row["w2"]
        check(isinstance(w2, int) and w2 > 0, "weight must be positive int")
        check(all(p in IDX for p in pats), f"bad pattern {pats}")
        if kind == "S":
            check(len(pats) == 2, "S row arity")
            lo, hi = pats  # f(hi) - f(lo) <= 0, hi dominates lo
            check(all(hi[i] >= lo[i] for i in range(3)) and hi != lo,
                  f"S row not dominating {pats}")
            lhs[IDX[hi]] += w2; lhs[IDX[lo]] -= w2
        elif kind == "P":
            check(len(pats) == 2, "P row arity")
            check(tuple(sorted(pats)) in pair_heads,
                  f"P row not canonical pair heads {pats}")
            if pats[0] == pats[1]:
                lhs[IDX[pats[0]]] += 2 * w2
            else:
                lhs[IDX[pats[0]]] += w2; lhs[IDX[pats[1]]] += w2
            rhs_total += w2
        elif kind == "M":
            check(len(pats) == 3, "M row arity")
            check(filler_ok(pats), f"M row heads not extendable {pats}")
            for p in pats:
                lhs[IDX[p]] += w2
            rhs_total += 2 * w2
        else:
            raise ArithmeticError(f"unknown kind {kind}")
    slack = [2 * CNT[i] - lhs[i] for i in range(len(PATS))]
    check(all(s >= 0 for s in slack), "dual infeasible: A^T w > cnt")
    obj2 = rhs_total + sum(slack)
    check(obj2 == 2 * target, f"dual objective {obj2}/2 != {target}")
    return Fraction(obj2, 2)

def main():
    here = os.path.dirname(os.path.abspath(__file__))
    # milestone arithmetic, by enumeration of counts
    check(sum(CNT) == math.comb(25, 8) == 1081575, "pattern counts")
    star = sum(CNT[i] for i, p in enumerate(PATS) if p[0] <= 1)
    check(star == TARGET == math.comb(25, 8) - math.comb(23, 8), "star count")
    check(math.comb(23, 8) == 490314 < TARGET, "clique count")
    with open(os.path.join(here, "cert_pattern_r8.json")) as fh:
        cert = json.load(fh)
    obj = verify(cert)
    kinds = {}
    for row in cert["rows"]:
        kinds[row["kind"]] = kinds.get(row["kind"], 0) + 1
    print(f"dual certificate ACCEPT: objective {obj} = target {TARGET}, "
          f"rows {kinds}")
    # falsifiers: each must be rejected
    import copy
    bad = copy.deepcopy(cert); bad["rows"] = bad["rows"][:-1]
    for name, mutate in [
        ("dropped row", lambda c: c["rows"].pop()),
        ("halved weight", lambda c: max(c["rows"], key=lambda r: r["w2"]).update(
            w2=max(c["rows"], key=lambda r: r["w2"])["w2"] // 2)),
        ("inflated weight", lambda c: max(c["rows"], key=lambda r: r["w2"]).update(
            w2=max(c["rows"], key=lambda r: r["w2"])["w2"] + 2)),
        ("reversed S row", lambda c: [r.update(pats=r["pats"][::-1])
                                      for r in c["rows"] if r["kind"] == "S"][:1]),
    ]:
        c2 = copy.deepcopy(cert); mutate(c2)
        try:
            verify(c2)
        except ArithmeticError:
            print(f"falsifier rejected: {name}")
        else:
            raise ArithmeticError(f"falsifier ACCEPTED: {name}")
    try:
        verify(cert, target=TARGET - 1)
    except ArithmeticError:
        print("falsifier rejected: target-1")
    else:
        raise ArithmeticError("falsifier ACCEPTED: target-1")
    # boundary: filler Hall tightness -- heads (0,1,19),(2,3,18),(4,5,17)
    # smallest heads extend (16 remaining vertices, 15 needed above c=2);
    # 19->20 is not a pattern (c<=19), and overlapping heads rejected.
    check(filler_ok([(0, 1, 2), (3, 4, 5), (6, 7, 8)]), "filler boundary ok")
    check(not filler_ok([(0, 1, 19), (2, 3, 19), (4, 5, 17)]), "overlap rejected")
    print("ALL PASS")

if __name__ == "__main__":
    main()
