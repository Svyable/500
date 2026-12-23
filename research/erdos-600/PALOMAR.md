# Preserving triangle coverage and density at even offsets

Sven Hardy Benson (Svyable) · Lean 4.19.0 · Std

## Statement

Write M(n,b) for the maximum number of edges of a simple graph of order n in which each edge lies in at least one triangle and at most b triangles. For n ≥ 1, b ≥ 1 and k ≥ 0,

    M(n+2k,b+2k)/(n+2k)² ≥ min(M(n,b)/n², 1/4).

This is Erdos600.even_density in Gap.lean. The implementation uses A r n = 2 M(n,r−1), counting both orientations. The result has no analytic hypotheses. The earlier Erdős 600 subsequence result in README.md uses a separate sparsity assumption.

At any feasible density 0 < c ≤ 1/4 this gives f_c(n+2k) ≤ f_c(n)+2k for the minimum possible maximum book size. In particular a jump of at least two forces a nonincrease at the next step. Erdos600.jump_recovery uses rational thresholds and explicit least feasible levels. The real-density interpretation follows directly from the parameter-free cross product in even_density.

## Proof to check

Cloning a vertex adds its degree in edges. Each old edge gains at most one triangle. Edges to the new vertex copy a nonempty old book. If m is the starting edge count, the two integral gains d,e available at successive extremal levels satisfy nd ≥ 2m and (n+1)e ≥ 2m+2d. See degree_step. These gains can be lower bounds on the available increase at each level and need not come from the same optimizer.

Suppose m ≥ cn². If e > d then d+e ≥ 2d+1 ≥ 4cn+4c. Otherwise (n−1)d ≥ 2cn², giving d ≥ 2c(n+1) for n > 1. The second inequality now gives e ≥ 2c(n+1). At n=1 the feasible starting density is zero. Either way the new count reaches c(n+2)². Iterate using the smaller of 1/4 and the starting density.

## Scope and replay

[Problem 80](https://www.erdosproblems.com/80) asks for growth. [Fox and Loh](https://arxiv.org/abs/1106.0290) study asymptotic bounds. This local inequality supplies no logarithmic lower bound and settles neither #80 nor #600. A targeted search for cloning and book-size increments found no matching statement. The argument is elementary and priority is unverified.

Run `sha256sum -c SHA256SUMS` in the extracted archive and `bash check.sh` with the pinned Lean on PATH. The build uses an empty directory, audits fifteen named dependency lists and replays project declarations against Std. Run `python3 package.py` to repeat the rounding checks and reconstruct the source zip. No submission or external validation is implied.
