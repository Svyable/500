#!/usr/bin/env python3
"""Locally refine the smallest grid values of 1+sum a^{-1-it} for {2,3,5}."""
import cmath
import json
import math

A = [2, 3, 5]


def value(t):
    s = 1 + 0j
    for a in A:
        s += cmath.exp(-(1 + 1j * t) * math.log(a))
    return s


def golden(lo, hi, steps=80):
    gr = (math.sqrt(5) - 1) / 2
    c = hi - gr * (hi - lo)
    d = lo + gr * (hi - lo)
    fc, fd = abs(value(c)), abs(value(d))
    for _ in range(steps):
        if fc < fd:
            hi, d, fd = d, c, fc
            c = hi - gr * (hi - lo)
            fc = abs(value(c))
        else:
            lo, c, fc = c, d, fd
            d = lo + gr * (hi - lo)
            fd = abs(value(d))
    t = (lo + hi) / 2
    z = value(t)
    return {"t": t, "modulus": abs(z), "re": z.real, "im": z.imag}


def main():
    centers = [142411.0, -142411.0]
    # coarse scan a wider window for local minima below 0.01
    mins = []
    step = 0.05
    t = 0.0
    prev = abs(value(0.0))
    cur_t = step
    cur = abs(value(cur_t))
    t = 2 * step
    while t <= 200000:
        nxt = abs(value(t))
        if cur <= prev and cur <= nxt and cur < 0.01:
            mins.append((cur, t - step))
        prev, cur = cur, nxt
        t += step
    mins.sort()
    refined = [golden(t0 - 0.1, t0 + 0.1) for _, t0 in mins[:12]]
    refined.sort(key=lambda r: r["modulus"])
    out = {
        "scan_step": step,
        "t_max": 200000,
        "local_minima_below_0.01": len(mins),
        "smallest_refined": refined[:8],
        "note": "Floating-point local minima. A positive modulus is not a nonvanishing proof.",
    }
    with open("/tmp/bc-search/receipts/967-refine.json", "w") as f:
        json.dump(out, f, indent=2)
    print(json.dumps(out, indent=2))


if __name__ == "__main__":
    main()
