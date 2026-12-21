# Submission target: 255-vertex restricted-U twins

**Proposed exact statement.** There exist two nonisomorphic ordinary
subcubic trees on 255 vertices with equal restricted U-polynomial through
14 deleted edges and unequal U-polynomial through 15 deleted edges.
The first claim contradicts [Conjecture 15, p. 11](https://arxiv.org/pdf/2002.08186#page=11):
its proposed smallest order at 14 cuts is 766. Neither minimality at
255 nor the unrestricted Stanley conjecture is claimed.

Keep the seven-vertex seed in [PR #286](https://github.com/Svyable/500/pull/286)
distinct: its 14-cut order is 511 and its weighted 30-cut witness is
a separate formalization. The branch here uses the three-vertex seed.

## One factorization closes the leading-term induction

Let X,Y be the next pair, let their evaluated root coordinates be
(a_X,b_X),(a_Y,b_Y), and let Δ be the previous 2×2 determinant.
The two identities in `PathTwins.Book.towerStep` imply

    b_X − b_Y = −t(t+2) Δ²,
    a_X − a_Y = −t²(t+3) Δ²,
    Δ_next = t Δ² [(t+2)a_Y − t(t+3)b_Y].

At t=0 the first coordinate of a rooted tree is 1, by the join
recursion. The bracket has constant coefficient 2. If Δ starts at
degree r with coefficient L, both the new determinant and the new
weighted closed difference start at degree 2r+1, with coefficients
2L² and −2L² respectively. The middle-rooted versus end-rooted
three-vertex seed has Δ=−t(3+4t+t²). With the seed at depth 0, for
depth n≥1 the vertex count is 4^(n+1)−1, the first differing cut is
2^(n+1)−1, and the weighted coefficient difference is
−2^(2^n−1)·3^(2^n). At depth 3 these are 255, 15, and −839808.

**Core-only alternative.** Evaluate at t=5. The bracket is 2 modulo
5, the seed determinant is −240, and the exact 5-adic valuation
therefore follows the same recurrence. Once the polynomial cut
difference is known divisible by t^r from the Gram argument, an
evaluation with exact valuation r rules out divisibility by t^(r+1).
It does not require formalizing polynomial leading coefficients.

Independent finite control: exact truncated integer coefficient
arithmetic checked both the determinant and weighted difference at
depths 1–6 (15 to 16,383 vertices). This is not the all-depth proof.

## Bridge to the published graph statement

For the rooted graph, index the generating sum by subsets of its
actual edge set. Give a deleted edge weight t, the root component
of order i weight z^i, and the other components of order j weight x_j.
At a join, split every edge subset into its two internal edge subsets
and the keep/delete choices for the two attaching edges. This split is
a bijection. A kept edge adds its subtree's root order to the new root
order. A deleted edge instead contributes t and closes that subtree's
root component. This proves exactly the join formula in `BOOK.md`
and works with multiplicities of equal-sized components.

Closing the top root produces the ordinary U cut sum: in a tree
deleting i edges gives exactly i+1 components, so the t-degree
cutoff 14 is precisely the paper's partition-length cutoff 15.
Replacing x_j by j is a specialization, so the weighted difference
at cut 15 implies a difference of ordinary polynomials at cut 15,
not merely of a different invariant. Agreement through cut 14 uses
the **unspecialized** Gram identity, not the weighted calculation.

For nonisomorphism, the two top rooted child structures are
pure/pure versus mixed/mixed. Inductively the antecedent rooted
trees differ. For depth at least 1 each root has two equal-sized
branches of size (N−1)/2; removing any other vertex leaves a larger
component. Hence an unrooted isomorphism would have to preserve the
unique centroid and would be a rooted isomorphism, contradiction.

## Certification gate

The scalar step is checked by `Book.lean` on the pinned source.
The coefficient induction and the ordinary graph interpretation
above are written proofs, not new Lean verification. For submission,
pin the exact ordinary-graph declaration, prove the edge-subset
bridge and the nonisomorphism in that model, then replay with
Comparator. Keep historical priority separate from verification.
