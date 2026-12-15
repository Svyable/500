#!/usr/bin/env python3
"""Independent mirror of Verifier.lean's compSeq/alphaOf/betaOf.

For sampled valid c (deterministic stride over all C(25,8), plus edge
cases), recompute the complement scan exactly as check_full.cpp does
(x = 0..24, x not in c) and verify the properties Lean proves for all c:
17 terms, strictly increasing, disjoint from c, coverage of [25],
alpha = s[0::2][:8], beta = s[1::2][:8] valid and alpha < beta
componentwise, alpha/beta/c pairwise disjoint.  Explicit raises only,
so this survives python3 -O.  Falsifier/boundary controls included.
"""
import itertools
import sys

TAU = tuple(3 * i + 2 for i in range(8))


def require(cond, msg):
    if not cond:
        raise SystemExit(f"REJECT: {msg}")


def comp_alpha_beta(c):
    s = [x for x in range(25) if x not in c]
    return s, tuple(s[2 * i] for i in range(8)), tuple(s[2 * i + 1] for i in range(8))


def valid_edge(e):
    return len(e) == 8 and all(0 <= e[i] < 25 for i in range(8)) and \
        all(e[i] < e[i + 1] for i in range(7))


def check_c(c):
    s, alpha, beta = comp_alpha_beta(c)
    require(len(s) == 17, f"complement length {len(s)} for {c}")
    require(all(s[i] < s[i + 1] for i in range(16)), f"s not increasing {c}")
    require(not set(s) & set(c), f"s meets c {c}")
    require(set(s) | set(c) == set(range(25)), f"coverage fails {c}")
    require(valid_edge(alpha) and valid_edge(beta), f"alpha/beta invalid {c}")
    require(all(alpha[i] < beta[i] for i in range(8)), f"alpha !< beta {c}")
    require(not set(alpha) & set(beta), f"alpha meets beta {c}")
    require(not set(alpha) & set(c) and not set(beta) & set(c),
            f"alpha/beta meets c {c}")
    return alpha, beta


def main():
    # Positive control: the Lean ctrlC example, exact alpha/beta.
    alpha, beta = check_c(tuple(2 * i for i in range(8)))
    require(alpha == (1, 5, 9, 13, 16, 18, 20, 22), f"ctrl alpha {alpha}")
    require(beta == (3, 7, 11, 15, 17, 19, 21, 23), f"ctrl beta {beta}")
    # Boundary: beta(ctrlC) is exactly threshold-dominated (>= tau),
    # so that pair row is valid but NOT supported in E; beta of the
    # clique edge (17..24) is far below tau and is supported.
    require(all(beta[i] >= TAU[i] for i in range(8)), "ctrl beta not >= tau")
    _, beta_top = check_c(tuple(range(17, 25)))
    require(beta_top == (1, 3, 5, 7, 9, 11, 13, 15), f"top beta {beta_top}")
    require(not all(beta_top[i] >= TAU[i] for i in range(8)),
            "top beta unexpectedly threshold")
    # Falsifier: s = 0..16 meets ctrlC, so alpha(s) meets ctrlC;
    # disjointness cannot be dropped (Lean ctrl_canonical_invalid).
    s_bad = list(range(17))
    alpha_bad = tuple(s_bad[2 * i] for i in range(8))
    require(bool(set(alpha_bad) & set(range(0, 16, 2))),
            "falsifier alpha unexpectedly disjoint")
    # Deterministic stride sample over all valid c.
    n = 0
    for idx, c in enumerate(itertools.combinations(range(25), 8)):
        if idx % 997 == 0:
            check_c(c)
            n += 1
    require(n > 1000, f"sample too small {n}")
    print(f"beta/compSeq mirror ok: ctrl exact, boundary tau, "
          f"falsifier rejected, {n} sampled c verified")
    return 0


if __name__ == "__main__":
    sys.exit(main())
