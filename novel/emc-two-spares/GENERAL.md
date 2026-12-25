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
Run `bash check.sh` for all eight modules.

## Charging many escapes at once

[Overlap.lean](Overlap.lean) counts single-centre holes as ordered pairs
of a centre and a tail. Fix s centres. For each test i choose a subset
Iᵢ of the centres, a tail pool Wᵢ avoiding all centres, and a matching
Gᵢ in F avoiding both Iᵢ and Wᵢ. Assume |Wᵢ| ≥ k|Iᵢ|. Then at least

    Bᵢ = binom(|Wᵢ|, k) max(0, |Gᵢ| + |Iᵢ| − s)

holes occur there. Indeed, a frame on those rows can keep at most
s − |Gᵢ| edges. Average over permutations of Wᵢ.

If H is the total number of missing star edges, **simultaneous** proves
for every nonnegative integer q

    2q Σ Bᵢ ≤ q(q+1) H + Σ_{i≠j} |Iᵢ ∩ Iⱼ| binom(|Wᵢ ∩ Wⱼ|, k).

The pairs are ordered. A hole counted d times contributes d(d−1) ordered
overlaps. The inequality follows from (d−q)(d−q−1) ≥ 0. This handles
arbitrary multiplicity, including holes common to all the tests.

For one outside edge per test, use all s rows and the entire remaining
pool. Then each pair costs at most s binom(n−s−|e ∪ f|, k).
**amplify** picks separated witnesses automatically. At most
binom(r,i) binom(n−s−r+i,i) outside edges f have |e ∪ f| ≤ r+i,
by choosing an (r−i)-face of e in f and completing it. Repeatedly remove
such a ball. Apply the preceding bound to the selected edges and use
H ≤ E + δ to iterate, where E counts escapes from these s centres.

| n | r | s | Star size | Single edge | Amplified | Allowed misses of an (s+1)-set |
|---|---|---|---|---|---|---|
| 25 | 8 | 2 | 591261 | 6435 | 16335 | 742 |
| 33 | 8 | 3 | 8031231 | 170544 | 245616 | 8469 |
| 51 | 10 | 4 | 7599645119 | 124403620 | 136612040 | 2969826 |

The middle two bounds on escapes apply at or above star size whenever
the s centres fail to cover F. The last column has a different meaning.
If *some* (s+1)-set misses at most that many edges, **sharp_25**,
**sharp_33** and **sharp_51** prove the star bound and characterize
equality by deleting a single centre from that set. This uses **shrink**.
These are sufficient conditions. No optimality of the thresholds is claimed.

## What the fixed centres cannot see

**blindSpot** works for every triple C on 33 points. Omit two of its
points and take the complete rank-eight layer on the remaining 31.
It has 7888725 edges and matching number at most three. Add all 736281
edges containing both omitted points. Every edge meeting C at most once
has unchanged status. The new family has 8625006 edges, exceeds both
EMC candidates and contains four disjoint edges. This refutes the
relaxation based only on that fixed projection. It is no counterexample
to EMC.

**cliqueCharge** detects the violation. Each added edge leaves 25 of the
31 points available. Matching number at most three would force at least
binom(25,8)/3 missing edges there, but none is missing. More generally
**cliquePressure** adds these charges across arbitrary edges, discounting
pairs by the size of the common tail layer. The remaining problem is
to control families far from both constructions when the projections
for different centre sets must all come from the same family.
