# A common value obstruction for the second move

Let p be an odd prime and work over any field of characteristic p. Write
q = floor(p/4), X = BA⁻¹ for the transition after the first two bases,
and D(x,i) = X(x,i) X⁻¹(i,x). For 0 ≤ s ≤ 2q, assume that for **each**
nonzero field value t there is **some** row with at least s entries of D
different from t. The row may depend on t.

Then at least sq permutations have a nonzero signed completion score.
Hence any list of fewer than sq prohibited second arrangements leaves an
online winning option against adaptive future bases. In particular a
single row with 2q zero products gives 2q² choices. A row with all
products distinct also suffices. The statement is vacuous at p = 3.

## Argument for review

Use the notation of [the two-position calculation](RawMoment.lean).
Write c = W − 2M and m = 2M. Suppose the score support S has fewer than
sq members. If c = 0, [quadratic_scores](Quadratic.lean) already excludes
this. Otherwise put t = −c/(2m), which is nonzero. Take the row x
provided by the hypothesis. Call a slot light if fewer than q members
of S put x there. The slot counts sum to |S|, so every set of at least
s slots contains a light slot. Choose one light slot with product
different from t and two other distinct light slots.

For each pair i,j of these slots remove x and all labels paired with x
at i,j in either order. There remain at least p − 2(q−1) ≥ 2q+2 labels.
There are more ordered distinct survivor pairs than 2|S|, so choose
y,z among them absent in both orders. For u,v any two of x,y,z,
the empty-pair identity is

    c + M (D(u,i)+D(u,j)+D(v,i)+D(v,j)) = 0.

Add the identities for xy and xz, subtract yz. This gives
c + m (D(x,i)+D(x,j)) = 0. Repeat on all three slot pairs and take the
same linear combination. The distinguished product equals t, a contradiction.

## Remaining question

An obstruction below 2q² would require one common nonzero value in at
least p+2−2q positions of **every** row. Row and column sums alone do
not exclude this. For example, a constant-one array plus a nonzero
alternating 2 by 2 perturbation preserves both sums. This example is
only an array, with no assertion that it comes from an inverse matrix.
A general result still needs control of common-value transitions.
Small score support would not by itself prove that other strategies fail.

Check with bash novel/476-prime-successor/check.sh. The formal endpoints
are concentration_scores, concentration_veto and sparse_veto in
[SparseVeto.lean](SparseVeto.lean). No historical priority claim.
