#!/usr/bin/env python3
"""Independent checker for Atlas #498 Ramsey R(5,5) certificates.

Labels: the 42-vertex coloring is classical (Exoo 1989, first graph of
McKay's r55_42some.g6); the 41-vertex coloring is classical circulant.
The n=43 coloring with 2 monochromatic K5s and the order-3 orbit
colorings are computational search residue from this work -- they are
NOT (5,5)-good and do not move any bound.  R(5,5) remains open in
[43, 46].  No bare asserts: every check raises explicitly, so this
passes identically under `python3` and `python3 -O`.
"""
import hashlib
import itertools
import json
import os
import re
import sys

HERE = os.path.dirname(os.path.abspath(__file__))


def require(cond, msg):
    if not cond:
        raise SystemExit("FAIL: " + msg)


def mono_sets(rows, n):
    out = []
    for S in itertools.combinations(range(n), 5):
        cols = {(rows[a] >> b) & 1 for a, b in itertools.combinations(S, 2)}
        if len(cols) == 1:
            out.append(S)
    return out


def decode_graph6(line):
    n = ord(line[0]) - 63
    bits = []
    for ch in line[1:]:
        v = ord(ch) - 63
        bits += [(v >> k) & 1 for k in range(5, -1, -1)]
    rows = [0] * n
    idx = 0
    for j in range(1, n):
        for i in range(j):
            if bits[idx]:
                rows[i] |= 1 << j
                rows[j] |= 1 << i
            idx += 1
    return n, rows


def packed(rows):
    return sum(r << (64 * i) for i, r in enumerate(rows))


def shift3(v):
    return 3 * (v // 3) + (v % 3 + 1) % 3


def main():
    with open(os.path.join(HERE, "cert.json")) as fh:
        cert = json.load(fh)

    # --- classical 42-vertex witness (Exoo / McKay) ---
    line = cert["graph6_42"]
    require(
        hashlib.sha256((line + "\n").encode()).hexdigest()
        == cert["graph6_42_sha256"],
        "graph6 sha256 mismatch",
    )
    n, rows = decode_graph6(line)
    require(n == 42, "graph6 n != 42")
    require(rows == cert["rows42"], "graph6 decode != rows42")
    require(sum(bin(r).count("1") for r in rows) == 2 * 425, "edge count != 425")
    degs = [bin(r).count("1") for r in rows]
    require(min(degs) == 19 and max(degs) == 22, "degree range != [19,22]")
    require(mono_sets(rows, 42) == [], "rows42 has a monochromatic K5")
    print("rows42: 0 mono K5 over C(42,5)=850668 (classical Exoo/McKay)")

    # --- classical circulant 41 ---
    rows41 = cert["rows41"]
    dists = {1, 2, 3, 5, 7, 10, 13, 15, 16, 17}
    for u in range(41):
        for v in range(41):
            if u == v:
                require((rows41[u] >> v) & 1 == 0, "rows41 diagonal")
            else:
                d = min(abs(u - v), 41 - abs(u - v))
                require(((rows41[u] >> v) & 1) == (1 if d in dists else 0),
                        "rows41 not the stated circulant")
    require(mono_sets(rows41, 41) == [], "rows41 has a monochromatic K5")
    print("rows41: circulant, 0 mono K5 over C(41,5)=749398 (classical)")

    # --- falsifier control: flip edge {0,12} in rows42 ---
    flip = list(rows)
    flip[0] ^= 1 << 12
    flip[12] ^= 1 << 0
    ms = mono_sets(flip, 42)
    require(len(ms) == 23, "flipped rows42 mono count != 23")
    require((0, 1, 2, 3, 12) in ms, "flipped mono set (0,1,2,3,12) missing")
    require(flip == cert["rows42_flip"], "rows42_flip mismatch")
    print("rows42_flip: 23 mono K5, incl. (0,1,2,3,12) (falsifier control)")

    # --- boundary controls ---
    require(mono_sets(rows, 4) == [], "n=4 boundary not vacuous")
    allred5 = [0b11111 ^ (1 << i) for i in range(5)]
    require(mono_sets(allred5, 5) == [(0, 1, 2, 3, 4)], "all-red K5 control")
    print("boundary: n=4 vacuous, all-red K5 rejected (controls)")

    # --- computational residue: n=43 with exactly 2 mono K5 ---
    rows43 = cert["rows43_best"]
    ms43 = mono_sets(rows43, 43)
    require(len(ms43) == cert["rows43_best_mono"] == 2,
            "rows43_best mono count != 2")
    degs43 = [bin(r).count("1") for r in rows43]
    require(all(18 <= d <= 24 for d in degs43), "rows43 degree window")
    print(f"rows43_best: exactly 2 mono K5 {ms43} (computational residue, "
          "NOT (5,5)-good)")

    # --- computational residue: order-3 orbit colorings ---
    for key, n in [("rows42_orbit_best", 42), ("rows45_orbit_best", 45)]:
        if key not in cert:
            continue
        orows = cert[key]
        # C3 invariance: color(u,v) == color(shift u, shift v)
        for u in range(n):
            for v in range(n):
                if u != v:
                    require(((orows[u] >> v) & 1)
                            == ((orows[shift3(u)] >> shift3(v)) & 1),
                            f"{key} not C3-invariant")
        got = len(mono_sets(orows, n))
        require(got == cert[key + "_mono"], f"{key} mono count mismatch")
        print(f"{key}: C3-invariant, {got} mono K5 (computational residue, "
              "NOT (5,5)-good)")

    # --- orbit encoding arithmetic ---
    for n, want_vars, lo in [(42, 287, 17), (43, 301, 18),
                             (44, 316, 19), (45, 330, 20)]:
        k, f = n // 3, n % 3
        vars_ = k + 3 * k * (k - 1) // 2 + f * k + f * (f - 1) // 2
        require(vars_ == want_vars, f"orbit var count n={n}")
        require(lo == n - 25, f"degree window n={n}")
    print("orbit vars: 287/301/316/330 at n=42/43/44/45; "
          "degree windows [n-25,24] from R(4,5)=25")

    # --- Lean literals match the JSON rows ---
    with open(os.path.join(HERE, "Ramsey498.lean")) as fh:
        lean = fh.read()
    for name, rows_ in [("cert42", rows), ("cert41", rows41),
                        ("cert42Flip", flip), ("certAllRed5", allred5)]:
        m = re.search(r"def " + name + r" : Nat :=\s*(\d+)", lean)
        require(m is not None, f"Lean literal {name} not found")
        require(int(m.group(1)) == packed(rows_),
                f"Lean literal {name} != packed rows")
    print("Lean cert literals == packed JSON rows (cert42/41/flip/allRed5)")

    # --- search residue table sanity ---
    for entry in cert["search_residue"]:
        require(entry["result"] in ("UNKNOWN", "best_mono"),
                "residue result label")
        if entry["result"] == "best_mono" and isinstance(entry["n"], int) \
                and entry["n"] >= 43:
            require(entry["best_mono"] > 0,
                    "a zero at n>=43 would be a record; recheck labels")
    print("search residue labels: UNKNOWN timeouts are not UNSAT, "
          "best_mono > 0 everywhere at n>=43")
    print("ALL CHECKS PASS")


if __name__ == "__main__":
    main()
