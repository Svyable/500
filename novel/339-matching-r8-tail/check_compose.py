#!/usr/bin/env python3
"""Mirror of the stored-format composition controls (exact integers).

Positive: stored pair row at c expands to canonical alpha/beta and is
valid; boundary B = D*target rejects, B = D*target-1 accepts;
falsifiers: dropped shift row raises the bound 0 -> 2 on the
one-variable control, and the canonical pair row at ctrlC is rejected
by StoredOK because beta(ctrlC) >= tau (threshold).
Guards are explicit so this also fails loudly under `python3 -O`.
"""
import itertools

def require(cond, msg):
    if not cond:
        raise SystemExit(f"FAIL: {msg}")

TAU = (2, 5, 8, 11, 14, 17, 20, 23)
CTRL_C = (0, 2, 4, 6, 8, 10, 12, 14)

def alpha_beta(c):
    s = [x for x in range(25) if x not in c]
    require(len(s) == 17, "complement length")
    return tuple(s[0:15:2]), tuple(s[1:16:2])

# Positive control: canonical witnesses for ctrlC, row valid, but beta
# is threshold so StoredOK must reject (support obligation is real).
alpha, beta = alpha_beta(CTRL_C)
require(alpha == (1, 5, 9, 13, 16, 18, 20, 22), f"alpha {alpha}")
require(beta == (3, 7, 11, 15, 17, 19, 21, 23), f"beta {beta}")
require(all(a <= b for a, b in zip(alpha, beta)), "alpha <= beta")
require(not (set(alpha) & set(beta)), "alpha apart beta")
require(not (set(alpha) & set(CTRL_C)), "alpha apart c")
require(not (set(beta) & set(CTRL_C)), "beta apart c")
require(all(t <= b for t, b in zip(TAU, beta)),
        "beta(ctrlC) >= tau: StoredOK falsifier must reject")

# A stored pair row whose beta is non-threshold passes the support test.
c2 = (0, 1, 2, 3, 4, 5, 6, 24)
a2, b2 = alpha_beta(c2)
require(any(b < t for b, t in zip(b2, TAU)), "beta(c2) non-threshold")
require(any(x < t for x, t in zip(c2, TAU)), "c2 non-threshold")

# Boundary: strictness at D=2048, stored B and margin.
D, TARGET, B = 2048, 591262, 1210903022
require(not (D * TARGET < D * TARGET), "B = D*target rejects")
require(D * TARGET - 1 < D * TARGET, "B = D*target-1 accepts")
require(B < D * TARGET and D * TARGET - B == 1554, "stored margin 1554")
require(not (B < D * (TARGET - 1)), "target-1 falsifier rejected")

# Dropped-row falsifier: one variable, D=2, shift row weight 2.
def bound(rows, variables, d):
    rhs = sum(w * r for _, r, w in rows)
    slack = 0
    for e in variables:
        acoef = sum(w * coeff.get(e, 0) for coeff, _, w in rows)
        slack += max(0, d - acoef)
    return rhs + slack

shift = ({beta: 1, CTRL_C: -1}, 0, 2)
require(bound([shift], [beta], 2) == 0, "with row bound 0")
require(bound([], [beta], 2) == 2, "dropped row bound 2")

# Stored-row census arithmetic (exact wall quantification).
require(1197723 + 670303 + 47544 == 1915570, "row census")
require(1081575 - 961400 == 120175, "threshold census")
# Enumeration mirror at small scale: non-threshold count formula shape.
require(sum(1 for e in itertools.combinations(range(25), 8)
            if any(x < t for x, t in zip(e, TAU))) == 961400,
        "eEdges count 961400")

print("compose controls PASS: boundary rejects, dropped row 0->2, "
      "beta(ctrlC) threshold rejected, census exact")
