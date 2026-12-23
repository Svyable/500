#!/usr/bin/env python3
"""Independent finite controls for the Erdős 539 suspension gadget.

Positive controls: base strip and one suspension satisfy the exact
cardinality formulas used in the Lean proof, at small scales.
Falsifier control: with separation M = 1 (violating the separation
hypothesis) the suspension positive-difference bound fails, showing the
separation hypothesis is load-bearing.
Boundary controls: W = 1, s = 0, and the scalar optimization at the
threshold log n = 1.
Scalar control: the C = 9 optimization inequalities hold on a grid, and
the cruder C = 5 analogue of the same chain fails (the chain, not the
theorem, is what is falsified there).
Tightened controls (Tighten.lean): base counts q <= 3W^2+2, r <= 4W^3,
the coefficient-8 gadget estimate at s = 1, and the C = 7/5 scalar
chain on a grid, with the C = 1 analogue of that chain failing.
"""
import math


def pos_diff(F):
    return {tuple(max(a - b, 0) for a, b in zip(x, y)) for x in F for y in F}


def diff(F):
    return {tuple(a - b for a, b in zip(x, y)) for x in F for y in F}


def base(W):
    L = W * W
    return [(i, j) for i in range(L + 1) for j in range(L + 1)
            if L <= i + j <= L + W - 1]


def susp(F, K, M=None):
    d = len(F[0])
    if M is None:
        M = max(abs(x[i] - y[i]) for x in F for y in F for i in range(d)) + 1
    return [tuple([j] + [x[i] + j * M for i in range(d)]
                  + [y[i] - j * M for i in range(d)])
            for j in range(K) for x in F for y in F]


def check(cond, msg):
    if not cond:
        raise AssertionError(msg)


def main():
    # Positive + boundary: base strip bounds (Lean: m >= W(W^2-W+1),
    # q <= 16W^2, r <= 16W^3), including W = 1.
    for W in range(1, 7):
        F = base(W)
        check(len(F) >= W * (W * W - W + 1), f"base size W={W}")
        check(len(F) * 2 >= W ** 3, f"base size half W={W}")
        check(len(pos_diff(F)) <= 16 * W * W, f"base q W={W}")
        check(len(diff(F)) <= 16 * W ** 3, f"base r W={W}")
    check(len(base(1)) == 2 and len(pos_diff(base(1))) == 3, "W=1 exact")

    # Tightened base counts (Bounds.lean / Tighten.lean): q <= 3W^2+2
    # (hence <= 4W^2 for W >= 2), r <= 4W^3.  Falsifier: q <= 2W^2 is
    # false already at W = 3 (exact q is ~2.5W^2).
    for W in range(1, 7):
        F = base(W)
        check(len(pos_diff(F)) <= 3 * W * W + 2, f"tight base q W={W}")
        check(len(diff(F)) <= 4 * W ** 3, f"tight base r W={W}")
        if W >= 2:
            check(len(pos_diff(F)) <= 4 * W * W, f"tight base q4 W={W}")
    check(len(pos_diff(base(3))) > 2 * 3 * 3, "q <= 2W^2 falsifier W=3")

    # Tightened gadget estimate at s = 1 (coefficient 8^t, t = 2):
    # m >= (1/2)^2 W^7, q <= (1/2) 8^2 W^4, r <= (1/2) 8^2 W^7.
    for W in (2, 3):
        S = susp(base(W), W)
        check(len(S) >= 0.25 * W ** 7, f"tight gadget m W={W}")
        check(len(pos_diff(S)) <= 0.5 * 64 * W ** 4, f"tight gadget q W={W}")
        check(len(diff(S)) <= 0.5 * 64 * W ** 7, f"tight gadget r W={W}")

    # Positive: one suspension, exact formulas from the Lean proof.
    for W in (1, 2, 3):
        F = base(W)
        S = susp(F, W)
        check(len(S) == W * len(F) ** 2, f"susp size W={W}")
        check(len(pos_diff(S)) <= len(pos_diff(F)) ** 2
              + 2 * (W - 1) * len(diff(F)), f"susp q W={W}")
        check(len(diff(S)) <= (2 * W - 1) * len(diff(F)) ** 2, f"susp r W={W}")

    # Falsifier: separation is load-bearing.  M = 1 violates
    # |x_i - y_i| < M and the q-bound fails already at W = 2.
    F = base(2)
    S_bad = susp(F, 2, M=1)
    bound = len(pos_diff(F)) ** 2 + 2 * (2 - 1) * len(diff(F))
    check(len(pos_diff(S_bad)) > bound,
          f"separation falsifier: {len(pos_diff(S_bad))} <= {bound}")

    # Scalar optimization chain (Lean Upper.lean), on a grid of log n.
    # t = largest power of two <= sqrt(L); W = ceil(exp(L/(4t)+1)).
    for L in [1.0, 2.0, 5.0, 10.0, 50.0, 100.0, 1000.0, 10000.0]:
        t = 1
        while 2 * t <= math.sqrt(L):
            t *= 2
        check(t <= math.sqrt(L) < 2 * t, f"depth L={L}")
        logW_lo = L / (4 * t) + 1          # log W >= this
        logW_hi = math.log(2) + L / (4 * t) + 1  # log W <= this
        # size: -t + (4t-1) logW_lo >= L
        check(-t + (4 * t - 1) * logW_lo >= L - 1e-9, f"size scalar L={L}")
        # q: 5t + 2t logW_hi <= L/2 + 9 sqrt(L)
        check(5 * t + 2 * t * logW_hi <= L / 2 + 9 * math.sqrt(L) + 1e-9,
              f"q scalar L={L}")

    # The same chain with C = 5 fails at large L (chain falsifier only).
    L = 10000.0
    t = 64
    check(5 * t + 2 * t * (math.log(2) + L / (4 * t) + 1)
          > L / 2 + 5 * math.sqrt(L), "C=5 chain should fail")

    # Tightened scalar chain (Tighten.lean): depth 3t <= sqrt(L) < 6t,
    # exact scale x = (L+t)/(4t-1); excess 23t/10 + 2t*x <= L/2 + (7/5)sqrt(L)
    # for L >= 144.  Boundary L = 144, t = 4 included.
    for L in [144.0, 200.0, 500.0, 1000.0, 10000.0, 100000.0, 1000000.0]:
        u = math.sqrt(L)
        t = 1
        while 6 * t <= u:
            t *= 2
        check(3 * t <= u < 6 * t, f"tight depth L={L}")
        x = (L + t) / (4 * t - 1)
        check(x >= 4, f"tight scale x>=4 L={L}")
        # size: -t + (4t-1) x = L exactly (log 2 <= 1 absorbed)
        check(abs(-t + (4 * t - 1) * x - L) < 1e-9, f"tight size L={L}")
        check(23 * t / 10 + 2 * t * x <= L / 2 + 7 * u / 5 + 1e-9,
              f"tight q scalar L={L}")

    # The same tightened chain with C = 1 fails at the boundary
    # L = 144, t = 4 (chain falsifier only).
    L, t, u = 144.0, 4, 12.0
    check(23 * t / 10 + 2 * t * (L + t) / (4 * t - 1) > L / 2 + u,
          "C=1 tight chain should fail")

    print("all controls passed")


if __name__ == "__main__":
    main()
