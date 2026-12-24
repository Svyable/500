# Erdős #460: two cuts, one lower bound

**Status: written reduction, not a solution.** This is Erdős Problem #460 on greedy coprimality, not ProofAtlas rank #460 (Heilbronn triangles). The lower bound on the last line is open. Scan offsets 0<a<n in increasing order, testing coprimality of the translates m=n−a. In the anchored convention also test against n. Let F(n) be the selected reciprocal sum in either convention.

Fix any 0<α≤1 and 0<θ<1. Let G(n) be the mass of the selected offsets 0<a<n, a≤n^α, with m>1 and least prime factor p(m)>a^θ. Then there is a constant C(α,θ) independent of n and of the convention such that

    0 ≤ F(n) − G(n) ≤ C(α,θ).

## The proof in two cuts

1. **Cut by factor size.** If p(m)≤a^θ, charge 1/a≤1/p(m)^(1/θ) to p(m). A prime is charged at most once: the selected translates are pairwise coprime. Thus all such charges cost at most the convergent sum ∑_{j≥2}j^(−1/θ)≤θ/(1−θ). The unit costs at most 1.

2. **Cut by offset size.** On a dyadic band A≤a<2A, sieve at z=floor(sqrt A). At most z selected translates have least prime factor at most z; every other translate survives the same interval upper sieve, whether or not it is forced by the greedy rule. The interval estimate already used in RoughLongBand, with Y≤2A, bounds the survivor count by O(A/log A+sqrt A·(1+log A)^3). Divide by A. For A=2^k the mass is O(1/k), uniformly in n; the error after division is exponentially decreasing in k up to a cubic factor. Summing from k≈α log₂ n to k≈log₂ n costs O(1+log(1/α)); absorb the finitely many small bands into the constant.

This proves the displayed reduction. It uses no chronology beyond pairwise coprimality. In particular, it does not need to prove that the stronger forced-rough subseries diverges.

## The one unsolved line

    For every M there is N such that, for every n≥N, G(n)>M.

For a first attempt set α=θ=1/2, and use the anchored convention. This is the same all-endpoint lower-bound problem after discarding two provably bounded regions; it is not a claim that the remaining sum is already easier to bound.

Why prefix compactness won't supply the line: given any fixed prefix length L, take an arbitrarily large multiple n of lcm(1,...,L). Every 2≤a≤L fails anchored coprimality since a divides both n and n−a. Only offset 1 survives within the prefix. This does not give a bounded full subsequence: its uncontrolled mass can move outward as n and L increase. The argument needs a growing range at one endpoint.

Why a fixed number of factor layers won't supply the known density-one growth: [the uniform factor-layer mean bound](https://github.com/Svyable/erdos-460/blob/6583169a6492f1813cc7258337db3e824b42fbfe/research/UniformFactorLayer.md) gives O(K) average for any K layers, even when the layers vary with N. It is a separate average obstruction, not an ingredient in the two-cut reduction.

## Verification and source of record

- [Written source pinned in erdos-460](https://github.com/Svyable/erdos-460/blob/005d5d0846b114a25206f0889eb8cb6c851a0c6d/research/BookReduction460.md).
- [Exact-head Lean audit for the finite interval split, analytic interval bound and abstract transfer](https://github.com/Svyable/erdos-460/actions/runs/50957767038/job/157312549989), commit [`10f889b`](https://github.com/Svyable/erdos-460/commit/10f889b3349b23427fa1a037c495b376b45b6088). The transfer takes a uniform remainder bound as an explicit premise.
- [Generic dyadic summation step at `cdf42ca`](https://github.com/Svyable/erdos-460/commit/cdf42ca0a05cc5c710ce077d8419796941af5903) is staged for exact-head replay. It is not a verified full cutoff, and the all-endpoint lower bound is open.

This entry records the proof route. Lean source and its dependency pins stay in `Svyable/erdos-460`; there is no duplicate build or status change in /500.
