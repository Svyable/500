# Atlas 477 · When a leaf forces a change of order

**Stitch.necessary** gives an infinite family of graceful trees with a
specified new leaf. Every way to insert the leaf into the given order
fails. A coordinated change of order succeeds. The successful labeling is
checked on exactly the original vertex IDs plus the new vertex. No
condition on the cycles of the weight permutation appears anywhere.

For b ≥ 1 set d = 2b+1 and m = 10d. The old tree has 2m vertices.
The proof works for every b, starting with 60 vertices. It gives a
family, leaving the unrestricted conjecture open.

## Two views of one tree

Use columns c = 0,…,2b and rows t = 0,…,q. Now m = d(q+1).
In row order let i = dt+c. Low vertex Lᵢ has ID and label i.
High vertex Hᵢ has ID m+i and label 2m−1−i.

* In each column take the path H₀,L₀,H₁,L₁,…,Hq,Lq with row subscripts.
* Connect each column c to the next by a single low-to-high edge.
  Use row 0 for c < b and row q for c ≥ b.

This is a tree by joining disjoint paths in a chain. This observation
is a written graph argument. Lean uses explicit edge lists and verifies
both permutations required for gracefulness, including all edge bounds.

For an edge LᵢHⱼ the weight is 2m−1−(i+j). The diagonal edges give
all even sums. The path steps give odd sums from d to 2m−2−d.
The first and last rows supply the remaining odd sums.

**Stitch.coordinates** checks that these are the same edges as the
column construction, up to a permutation. In column order, reverse the
ranks in every odd column on both sides. Each column occupies its own
interval of sums. Each connecting edge has precisely the single missing
sum between intervals.

**Stitch.coordinated** adds a leaf at L_(dt) in column zero for every
t ≤ q. Insert the new high vertex just after high rank t in column order.
The edges through sum 2t stay fixed in sum coordinates. The rest shift
by one, leaving 2t+1 for the new edge. [Repair.lean](Repair.lean) pulls
the result back to the row IDs and proves both full permutations.
**Stitch.collection** supports any finite list of requests with arbitrary
multiplicities in column zero, in the updated column coordinates.

## Why order preservation fails

Remove the new label c and compress the other labels. Count old vertices
whose compressed label differs from its original label.
**Stitch.displacement** proves at least b changes are required when

    d ≤ c ≤ m−d   or   m+d ≤ c ≤ 2m−d.

This holds for every attachment vertex. For example in the lower interval,
take i = c−b,…,c−1. The edge LᵢH_(i+d) gains one under insertion.
It collides with the unchanged diagonal at i+b. The b pairs have disjoint
endpoints. The other interval uses the diagonal at i+b+1.

For q = 9 attach at L_(5d). In the remaining windows near 0, m and 2m,
[Forced.lean](Forced.lean) finds an old edge with the same weight as
the new edge if all old ranks stay fixed. Thus even the best choice of
insertion position needs a change. A stronger unbounded result with
free insertion position has a [written argument](LIMIT.md).

## General tools and scope

[Spec.lean](Spec.lean) defines the targets. A good tile has low ranks
0,…,a and high ranks 0,…,b, with edge sums permuting 0,…,a+b.
It gives an ordinary α-labeling by reversing the high ranks.

* **Stitch.rules** joins two tiles at complementary ranks, mirrors both
  sides, and allows any graceful graph between the two sides with a
  bridge at the stated rank. Its internal weights are 1,…,n, the bridge
  has weight n+1, and the outside weights start at n+2.
* **Stitch.criterion** characterizes insertion of k > 0 consecutive high
  leaves after y at low parent x. This particular update works exactly
  when high ranks through y carry exactly the sums through x+y.
  For necessity, score each sum s by |2s−(2x+2y+k+1)|. Of s and s+k
  the prescribed choice is strictly farther from the center. Any wrong
  choice lowers the total score and contradicts the permutation.
* **Stitch.compatible** proves that any list of initially valid requests
  can be made in the given order. Later cuts move to account for earlier
  insertions. Repeated sites are allowed.

Related work includes [α-trees over paths and caterpillars](https://combinatorialpress.com/um-articles/vol-123/alpha-trees-over-paths-and-caterpillars/)
and [Younso on prescribed path extensions](https://arxiv.org/abs/2612.01478).
The latter discusses a two-edge arm and limitations of consecutive
insertion. The questions here concern a single leaf, a fixed initial
order and the number of old ranks that must change. A scoped literature
search found no identical quantitative statement. No priority claim
is made for the underlying α-labeling constructions or these bounds.

Run `bash novel/477-stitch/check.sh` with Lean 4.36.0. It replays every
module, audits all eight declarations and compares them to a challenge
importing only Spec. Only the generated challenge uses placeholders.
The negative control deliberately moves a bridge off its required rank.
