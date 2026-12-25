# Stability of disjoint choices with spare points

Let m labelled rows each contain the N = binom(n,k) possible k-sets of an
n-point pool. A frame chooses one set in every row, all pairwise disjoint.
Suppose at least t choices in every frame are deleted, with 0 ≤ t ≤ m.

* The minimum number of deleted entries is tN whenever n ≥ mk.
* If n > mk, the only minima delete all entries in t rows.
* The strict inequality matters. At n = mk and t = 1, deleting every
  entry containing a fixed point works at the minimum. For m ≥ 2 and
  k ≥ 1 it leaves every row partially deleted.

## Quantitative statement

Write the deletion count as tN + δ. For s ≥ 1 spare points with
mk+s ≤ n put d = ceil(k/s). If row i loses a entries, then

    a(N−a) ≤ d N δ.

In particular its minority side has at most 2dδ entries. If
(2md+1)δ < N, rounding each row by majority selects exactly t rows
and changes at most 2mdδ entries. This is an upper bound on edit
distance. No optimality claim is made for its constant.

## Argument

Give an entry any nonnegative integer weight, with frame totals at
least t. Permute all the points together. Each entry in a given row is
equally likely, so the mean frame total is the total weight divided by N.
The expected excess above t is δ/N.

Two k-sets differing in at most s points can occupy the same row with
the other rows unchanged. Their union leaves room for the other m−1
choices. Apply the same permutation to both frames. The positive part
of the weight difference is bounded by the excess of the first frame.
Walk between any two k-sets in at most d such steps. Average the second
endpoint over the layer. The result in **Rainbow.stability** is

    sum over ordered X,Y of max(wᵢ(X)−wᵢ(Y),0) ≤ d N δ.

For binary weights the sum is a(N−a). With zero excess every row is
constant. For positive excess sum the row minority bounds. Rounding
to a different number of whole rows would move the total by at least
N−δ, more than the available edit budget.

## Matching application

Take any family with no matching of size m+1. Fix m centres and a matching
of t members avoiding those centres. Choose any n other points outside
the centres and the matching. Record each absent edge consisting of one
centre and k pool points. In every frame the present edges can be
adjoined to the fixed matching, so at least t choices must be absent.
**Rainbow.forced** proves this implication. **Rainbow.matching_repair**
gives the sharp count and all equality patterns on the recorded edges.
**Rainbow.model_sharp** keeps the prescribed matching and all the rows
at m−t remaining centres. This attains the count. The classification
concerns only these single-centre entries, not the rest of the family.

For example, at rank eight on 25 vertices, take two centres and one
outside edge. The remaining 15 points give N = binom(15,7) = 6435.
At least 6435 entries are absent. Up to 221 extra deletions, the pattern
is within 28δ edits of one missing row.

This is a local statement valid for any matching parameter. The separate
[all-rank proof](../emc-resolution/README.md) handles the global maximum
for matching number at most two. No general Erdős matching resolution
or priority claim is made here.

Run `bash check.sh` for the pinned Lean build, axiom reports and replay.
