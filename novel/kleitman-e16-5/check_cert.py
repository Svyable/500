#!/usr/bin/env python3
"""Exact checker for the e(16,5) LP-dual certificate. No floats.

Certificate format (cert.json):
  {"D": int, "layer": L, "target": T, "rows": [row, ...]}
Row kinds (x_m = 1[m in F], F shifted + upset + no 5 disjoint members,
masks of popcount <= L):
  monoShift  [m, m', w]        x_m - x_m' <= 0, m' one-step shift-down of m
  monoUpset  [m, m', w]        x_m - x_m' <= 0, m' = m plus one bit
  upper      [m, w]            x_m <= 1
  shadow     [terms, shadows, trig, w]
                               sum_{t in terms} x_t <= |terms| - 1, where
                               shadows are 5 pairwise disjoint nonempty masks,
                               shadows[i] componentwise <= terms[trig[i]]
                               (so shadows[i] in F if terms[trig[i]] in F,
                               by shiftedness; all terms in F would give
                               5 pairwise disjoint members).
Weighted sum: every popcount-<=L mask gets coefficient >= D and total
RHS < (target+1)*D, hence at most `target` such masks occur.
Exact integer arithmetic throughout; the float LP that found the dual
is not part of the proof.
"""
import json, copy, sys
from collections import defaultdict, Counter

N = 16

def pop(m):
    return bin(m).count("1")

def elems(m):
    return [i for i in range(N) if m >> i & 1]

def fail(msg):
    raise SystemExit(f"FAIL: {msg}")

def require(cond, msg):
    if not cond:
        fail(msg)

def comp_le(w, t):
    """w componentwise <= t (same popcount, sorted elements)."""
    ew, et = elems(w), elems(t)
    return len(ew) == len(et) and all(a <= b for a, b in zip(ew, et))

def check_cert(cert):
    D, L, target = cert["D"], cert["layer"], cert["target"]
    require(D > 0 and 1 <= L <= 16 and target > 0, "bad header")
    coeff = defaultdict(int)
    rhs = 0
    kinds = Counter()
    for row in cert["rows"]:
        kind = row[0]
        kinds[kind] += 1
        if kind in ("monoShift", "monoUpset"):
            _, m, mp, w = row
            require(w > 0 and pop(m) <= L and pop(mp) <= L, f"bad mono {row}")
            if kind == "monoShift":
                diff = [i for i in range(N) if (m >> i & 1) != (mp >> i & 1)]
                require(len(diff) == 2 and diff[0] < diff[1]
                        and (mp >> diff[0] & 1) and (m >> diff[1] & 1),
                        f"monoShift not a shift {row}")
            else:
                require(m & mp == m and pop(mp) == pop(m) + 1,
                        f"monoUpset not superset+1 {row}")
            coeff[m] += w
            coeff[mp] -= w
        elif kind == "upper":
            _, m, w = row
            require(w > 0 and pop(m) <= L, f"bad upper {row}")
            coeff[m] += w
            rhs += w
        elif kind == "shadow":
            _, terms, shadows, trig, w = row
            require(w > 0 and 1 <= len(terms) <= 5
                    and len(set(terms)) == len(terms)
                    and all(pop(t) <= L for t in terms),
                    f"bad shadow terms {row}")
            require(len(shadows) == 5 and len(trig) == 5,
                    f"shadow needs 5 shadows {row}")
            for i, s in enumerate(shadows):
                require(s != 0 and 0 <= trig[i] < len(terms)
                        and comp_le(s, terms[trig[i]]),
                        f"shadow {i} not componentwise <= trigger {row}")
                for s2 in shadows[i + 1:]:
                    require(s & s2 == 0, f"shadows not disjoint {row}")
            for t in terms:
                coeff[t] += w
            rhs += w * (len(terms) - 1)
        else:
            fail(f"unknown row kind {kind}")
    small = [m for m in range(1 << N) if pop(m) <= L]
    for m in small:
        require(coeff[m] >= D, f"mask {m} coeff {coeff[m]} < D={D}")
    require(rhs < (target + 1) * D,
            f"RHS {rhs} >= {(target + 1) * D}")
    return {"D": D, "layer": L, "target": target, "rows": len(cert["rows"]),
            "kinds": dict(kinds), "rhs": rhs,
            "min_coeff": min(coeff[m] for m in small),
            "small_masks": len(small)}

def main():
    path = sys.argv[1] if len(sys.argv) > 1 else "cert.json"
    with open(path) as f:
        cert = json.load(f)
    info = check_cert(cert)
    # Construction check: P = {|E| + |E cap {0,1,2}| >= 4}, |P| = 65116,
    # ground weight 19 < 20 so no 5 pairwise disjoint members.
    pcount = sum(1 for m in range(1 << N)
                 if pop(m) + pop(m & 7) >= 4)
    require(pcount == 65116, f"|P| = {pcount}")
    large = sum(1 for m in range(1 << N) if pop(m) > cert["layer"])
    require(info["target"] + large >= 65116, "target+large < |P|")
    # Falsifiers: mutated certificates must be rejected.
    def rejects(mut, why):
        try:
            check_cert(mut)
        except SystemExit:
            return
        fail(f"falsifier accepted: {why}")
    mut = copy.deepcopy(cert)
    # drop a row with positive weight
    mut["rows"] = mut["rows"][1:]
    rejects(mut, "dropped row")
    mut = copy.deepcopy(cert)
    for row in mut["rows"]:
        if row[0] == "shadow":
            row[2][0] = row[2][1]  # overlapping shadows
            break
    rejects(mut, "overlapping shadows")
    mut = copy.deepcopy(cert)
    for row in mut["rows"]:
        if row[0] == "shadow":
            row[2][0] = 0  # empty shadow
            break
    rejects(mut, "empty shadow")
    mut = copy.deepcopy(cert)
    mut["D"] += 1
    rejects(mut, "D+1")
    print(f"PASS cert D={info['D']} layer={info['layer']} "
          f"target={info['target']} rows={info['rows']} kinds={info['kinds']} "
          f"rhs={info['rhs']} min_coeff={info['min_coeff']} "
          f"small={info['small_masks']} large={large} |P|={pcount}")

if __name__ == "__main__":
    main()
