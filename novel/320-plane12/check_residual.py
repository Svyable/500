"""Exact checker for the residual-40-lines packet (Atlas 320, lane #5).
Run: python3 -O check_residual.py  (explicit guards)"""
from fractions import Fraction
import itertools

def check(cond, msg):
    if not cond:
        raise ArithmeticError(msg)

def main():
    # counts
    check(27 + 130 == 157 and 117 + 40 == 157, "points/lines")
    check(40 * 13 == 130 * 4 == 520, "residual incidences")
    check(40 * 39 // 2 == 130 * 6 == 780, "line pairs = point line-pairs")
    check(10 * 4 == 40, "secant-residual meeting average")
    check(9 * 9 == 81 and 130 - 1 - 81 == 48, "nonjoined degree 48")
    # Gram eigenvalues arithmetic: N^T N = 12I + J40
    check(12 + 40 == 52 and 52 - 4 == 48 and 12 - 4 == 8, "spectrum")
    # uniform fractional incidence fails Gram by 3/10
    u = Fraction(1, 10)
    check(40 * u == 4 and 130 * u == 13, "uniform row/col sums")
    check(130 * u * u == Fraction(13, 10) != 1, "uniform pair inner")
    check(Fraction(13, 10) - 1 == Fraction(3, 10), "uniform excess 3/10")
    # collapse identity: x - x^2 = x(1-x) >= 0 on [0,1], =0 iff binary
    for num in range(0, 21):
        x = Fraction(num, 20)
        check(x - x * x == x * (1 - x) >= 0, "deficit identity")
        check((x - x * x == 0) == (x in (0, 1)), "deficit zero iff binary")
    # falsifier: a genuinely fractional row sum 4 has sumsq < 4
    row = [Fraction(1, 2)] * 8 + [Fraction(0)] * 32
    check(sum(row) == 4 and sum(v * v for v in row) == 2 < 4,
          "fractional row deficit")
    # boundary: binary row attains sumsq = row sum
    row = [Fraction(1)] * 4 + [Fraction(0)] * 36
    check(sum(row) == 4 and sum(v * v for v in row) == 4, "binary row tight")
    # Ternary-example control: 2323 parallel classes, disjoint-pair
    # multiplicity ranges 4..37, so uniform class weights (total 130)
    # give pair coverage mult*130/2323, never the required 1: the
    # uniform fractional control does not survive the class cover here.
    import os, sys
    sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
    from example import blocks
    from collections import Counter
    B = list(blocks())
    masks = [sum(1 << x for x in l) for l in B]
    rows_pts = [[i for i, l in enumerate(B) if x in l] for x in range(27)]
    classes = []
    def visit(rem, sel):
        if rem == 0:
            classes.append(tuple(sorted(sel))); return
        first = (rem & -rem).bit_length() - 1
        for i in rows_pts[first]:
            if rem & masks[i] == masks[i]:
                visit(rem ^ masks[i], sel + [i])
    visit((1 << 27) - 1, [])
    check(len(classes) == 2323, "ternary classes")
    mult = Counter()
    for cl in classes:
        mult.update(itertools.combinations(cl, 2))
    pairs = [(i, j) for i, j in itertools.combinations(range(117), 2)
             if not masks[i] & masks[j]]
    vals = [mult[p] for p in pairs]
    check(len(pairs) == 4680 and min(vals) == 4 and max(vals) == 37,
          "multiplicity range 4..37")
    check(all(Fraction(v * 130, 2323) != 1 for v in vals),
          "uniform class weight pair coverage != 1")
    print("residual counts, uniform Gram failure (excess 3/10), collapse "
          "identity, ternary multiplicity 4..37: ALL PASS")

if __name__ == "__main__":
    main()
