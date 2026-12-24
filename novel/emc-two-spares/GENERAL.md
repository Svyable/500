# Arbitrary matching numbers

Let F consist of r-sets of an n-set, with no s+1 disjoint members.
Write m = s+1 and T = binom(n,r) − binom(n−s,r). An s-star consists
of all r-sets meeting a prescribed s-set. It has size T.

## A quantitative obstruction throughout n > mr

Put k = r−1. For any m-set C of centres write E(C) for the number of
edges missing C entirely. Take b ≤ n−mr and d with db ≥ k, for instance
b = n−mr and d = ceil(k/b). Suppose |F| + δ ≥ T for δ ≥ 0.

**MiddleEMC.separation** proves that either deleting one point of C
gives an s-cover of F, or

    (1 + md) (E(C) + δ) ≥ binom(n−s−r,k).

In particular if |F| ≥ T and F is not a full s-star, the inequality
holds for *every* m-set. At (n,r,s) = (25,8,2) the right side is
6435 and the multiplier is 22, forcing at least 293 exceptions per
triple when δ = 0.

1. Count holes in the m-star. Pascal gives its size T + N with
   N = binom(n−m,k). The missing edges meeting C exactly once have
   row counts aᵢ totalling at most N + E(C) + δ. A disjoint choice
   of k-tails must lose a row, so their sum is at least N.
2. Choose the largest row count a. Then ma ≥ N. The [row stability
   theorem](RAINBOW.md) gives a(N−a) ≤ dN(E(C)+δ). Removing this centre
   creates at most N−a new exceptions. This proves **shrink**.
3. If even one edge avoids the remaining s centres, choose disjoint
   tails outside those centres and the edge. Again a row must be lost.
   Averaging gives at least binom(n−s−r,k) holes in the s-star (**escape**).
   Each is paid for by an exception or the original deficit.

## Exact extrema in two ranges

* **PartitionEMC.diagonal** and **maximum** give binom(mr−1,r) for
  n = mr, m ≥ 3, r ≥ 1, with equality exactly for all sets avoiding
  one point. Permutation averaging forces one absent block in each
  partition at equality. Exchanging two blocks preserves their total
  absence count. A transition between adjacent sets then propagates
  across the layer. **strict_above** excludes equality in the averaged
  partition bound once n > mr.
* **FarEMC.sharp** and **maximum** give T with only full s-stars at
  equality for r ≥ 2, s ≤ n and

      sr² binom(n−2,r−2) < binom(n−s,r−1).

  **large_range** gives the sufficient condition
  (sr²+s−1)(r−1) < n−1 for s ≥ 1 and 2 ≤ r ≤ n.
  Peel a point if avoiding it reduces the matching number. Otherwise
  each point has a matching of size s avoiding it. Every edge through
  this point must meet that matching, bounding its degree. One matching
  covers the family and lets us sum these bounds. **gap** keeps the
  difference between the two sides of the binomial test as a guaranteed
  deficit if there is no s-cover.

These proofs treat classical regimes of the Erdős matching problem
independently. No priority claim. The intermediate case with many
exceptions and no small cover still needs an upper bound by
max(T, binom(mr−1,r)). No external certificate is assumed.
Run `bash check.sh` for all five modules.
