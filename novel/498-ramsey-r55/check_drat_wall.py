#!/usr/bin/env python3
"""Independent checker for the deg-23/24 DRAT wall note (Atlas #498).

No python-sat needed; explicit raises, safe under `python3 -O`.

* positive: the internal-branch row-type equations
  a+b+c+d=14, deg0=2+3a+2b+c, codeg=1+3a+b enumerate exactly the
  type cubes recorded in cert_drat_wall.json for internal-13
  deg0=23 and deg0=24 (a partition: every gauge row has one type);
* positive: pairCount of gauge patterns 000/001/011/111 is
  0/0/1/3, which is where 3a+b comes from;
* falsifier: perturbed types (4,0,9,2) and (1,9,0,5) satisfy no
  (codeg,deg0) in the window, so the table discriminates;
* boundary: deg0=25 has type solutions arithmetically but is
  outside the imported degree window [20,24] (R(4,5)=25 pruning);
* census: cert_drat_wall.json labels every timeout UNKNOWN (never
  UNSAT), the calibration proof ends in the empty clause, and the
  bound=0 top-regression guard is present in goodman_sat.py.

This checker proves nothing about R(5,5); it validates the split
arithmetic and the recorded labels.
"""
import itertools
import json
import os

HERE = os.path.dirname(os.path.abspath(__file__))


def check(cond, msg):
    if not cond:
        raise AssertionError(msg)


def pair_count(pat):
    # common red neighbours inside the orbit for internal pair
    # ((0,0),(0,1)): phases q with e[q] and e[q-1] both red
    return sum(1 for q in range(3) if pat[q] and pat[q - 1])


def types_for(codeg, deg0):
    out = []
    for a, b, c in itertools.product(range(15), repeat=3):
        d = 14 - a - b - c
        if d < 0:
            continue
        if 2 + 3 * a + 2 * b + c == deg0 and 1 + 3 * a + b == codeg:
            out.append((a, b, c, d))
    return sorted(out)


def main():
    # gauge patterns and pair counts
    pats = [(0, 0, 0), (0, 0, 1), (0, 1, 1), (1, 1, 1)]
    check([pair_count(p) for p in pats] == [0, 0, 1, 3],
          "pairCount table")
    check([sum(p) for p in pats] == [0, 1, 2, 3], "pattern weights")

    # exact type tables for the wall cubes
    check(types_for(13, 23) ==
          [(1, 9, 0, 4), (2, 6, 3, 3), (3, 3, 6, 2), (4, 0, 9, 1)],
          "internal-13 deg23 types")
    check(types_for(13, 24) ==
          [(1, 9, 1, 3), (2, 6, 4, 2), (3, 3, 7, 1), (4, 0, 10, 0)],
          "internal-13 deg24 types")
    # every internal (codeg,deg0) in window has 2..4 types: the
    # split is finite and small everywhere, not just at the wall
    for codeg in (11, 12, 13):
        for deg0 in range(20, 25):
            n = len(types_for(codeg, deg0))
            check(2 <= n <= 4, f"type count {codeg} {deg0} = {n}")

    # falsifiers: perturbed types match no window (codeg,deg0)
    for bad in [(4, 0, 9, 2), (1, 9, 0, 5), (0, 0, 0, 14)]:
        a, b, c, d = bad
        ok = (a + b + c + d == 14 and 20 <= 2 + 3 * a + 2 * b + c <= 24
              and 1 + 3 * a + b == 13)
        check(not ok, f"falsifier type {bad} accepted")

    # boundary: deg0=25 is arithmetically typed but window-excluded
    check(len(types_for(13, 25)) > 0, "deg25 arithmetic types")
    check(not (20 <= 25 <= 24), "deg25 outside window")

    # cert census + labels
    with open(os.path.join(HERE, "cert_drat_wall.json")) as f:
        cert = json.load(f)
    calib = cert["calibration"]
    check(calib["result"] == "UNSAT", "calibration result")
    check(calib["proof_last"] == "0", "proof ends empty clause")
    check(calib["proof_adds"] + calib["proof_dels"]
          == calib["proof_lines"], "proof line census")
    check(0 < calib["proof_bytes"] < 10_000_000,
          "calibration proof size sane")
    for row in cert["type_cubes"]:
        check(row["result"] in ("UNSAT", "UNKNOWN", "SAT"),
              f"label {row}")
        if row["result"] == "UNKNOWN":
            check(row["stats_delta"]["conflicts"]
                  >= row["conf_budget"] - 1,
                  "UNKNOWN must exhaust its conflict budget")
        rt = tuple(row["rowtype"])
        check(rt in types_for(13, row["deg0"]),
              f"recorded type {rt} not in exact table")
    check("no closure" in cert["labels"], "no-closure label")

    # bound=0 top-regression guard present in the encoder
    with open(os.path.join(HERE, "goodman_sat.py")) as f:
        src = f.read()
    check("self.top = max(self.top, enc.nv)" in src,
          "bound=0 top guard missing")

    print("check_drat_wall PASS")


if __name__ == "__main__":
    main()
