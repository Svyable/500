#!/usr/bin/env python3
"""Grid search for a real t with 1 + sum_{a in A} a^{-1-it} = 0.

This does not certify non-vanishing. It records the smallest modulus found
on the searched grid, for the finite open cases of Erdős 967.
"""
import argparse
import cmath
import json
import math
import time


def value(A, t):
    s = 1 + 0j
    for a in A:
        s += cmath.exp(-(1 + 1j * t) * math.log(a))
    return s


def scan(A, t_max, steps, deadline):
    best = None
    checked = 0
    # also scan negative t by symmetry of modulus? the function is not even in a way
    # that removes the sign, so scan both signs.
    for sign in (1.0, -1.0):
        for i in range(steps + 1):
            if time.time() > deadline:
                return best, checked, True
            t = sign * t_max * i / steps
            z = value(A, t)
            mod = abs(z)
            checked += 1
            if best is None or mod < best["modulus"]:
                best = {"t": t, "modulus": mod, "re": z.real, "im": z.imag}
    return best, checked, False


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--t-max", type=float, default=1e6)
    ap.add_argument("--steps", type=int, default=2_000_000)
    ap.add_argument("--seconds", type=float, default=300)
    ap.add_argument("--out", required=True)
    args = ap.parse_args()
    families = [
        [2, 3, 5],
        [2, 3, 5, 7],
        [2, 3, 7],
        [2, 4, 8],
        [3, 5, 7],
        [2, 3, 5, 7, 11],
        [4, 6, 9, 10],
    ]
    t0 = time.time()
    deadline = t0 + args.seconds
    rows = []
    timed_out = False
    for A in families:
        best, checked, to = scan(A, args.t_max, args.steps, deadline)
        rows.append({"A": A, "best": best, "checked": checked, "timed_out": to})
        print(A, best, "checked", checked, flush=True)
        if to:
            timed_out = True
            break
    receipt = {
        "t_max": args.t_max,
        "steps_per_sign": args.steps,
        "elapsed_sec": round(time.time() - t0, 3),
        "timed_out": timed_out,
        "rows": rows,
        "note": "A small modulus is not a zero unless an interval certificate isolates it. No zero is claimed from this grid.",
    }
    with open(args.out, "w") as f:
        json.dump(receipt, f, indent=2)


if __name__ == "__main__":
    main()
