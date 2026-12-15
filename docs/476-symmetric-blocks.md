# Large symmetric blocks in online Rota

Written proof for review, separate from the Lean endpoints in Spread.lean.
Let n=p+1 for an odd prime p, and use the normalized pair I,C over any
field of characteristic p. Write Y=C⁻¹. Let S consist of the permutations
with nonzero second-row score. There is an online continuation for each
such permutation by the existing freezing argument.

**Claim.** Suppose a set U of m≥6 indices has the following symmetry.
Simultaneously permuting the rows and columns of C by any permutation of U,
extended by the identity elsewhere, leaves C unchanged. Suppose either

* U is the whole index set, or
* there are distinct i,x in U with C(x,i)Y(i,x) ≠ 1.

Then |S| ≥ m(m−1)/2. In particular the full bound holds for every
invertible αI+βJ with J the all-ones matrix, with no further restriction
on the two scalars. This includes cases where the column differences
in Spread.lean are supported at only two labels.

**Equivariance.** Fix such a permutation σ. In the definition of placed
in Transfer.lean replace every board permutation q_l by σ q_l σ⁻¹,
leaving the basis index l unchanged. The board sign stays fixed. Replace
r by σ r σ⁻¹. At slot σj the column matrix is the old matrix at j with
its coordinate rows permuted by σ. This follows entrywise for the first
lock, for the second lock by the hypothesis on C, and for each remaining
identity cell. The determinant signs multiply to sign(σ)^n=1. Thus
S is invariant under the conjugation action of Sym(U).

**Finding a move.** In the full case choose_second_avoiding with the
identity banned supplies a nonidentity r in S. In the second case
sum_marked and one_mark give the sum of scores with r(i)=x as
det(C) M(a,b,i,j) (1−C(x,i)Y(i,x)) for any j≠i. This is nonzero by
M_ne. Hence in both cases some r in S has an edge i→x inside U with i≠x.

**Restricting cycles.** Delete the symbols outside U from every cycle of r,
discarding empty cycles. The resulting permutation of U is nonidentity
because the edge i→x survives. Deletion commutes with conjugation by
Sym(U). Consequently the image of S contains the entire conjugacy class
of this permutation of U.

**Class size.** If there is a cycle of length at least three, every ordered
triple of distinct symbols occurs consecutively in some conjugate.
Each conjugate covers at most m triples, giving at least (m−1)(m−2)
conjugates, enough for m≥6. Otherwise there are k≥1 disjoint transpositions.
Their class has size m! / ((m−2k)! 2^k k!). Dividing by m(m−1)/2 gives
1 for k=1 and (m−2)(m−3)/4 for k=2. For k≥3 the ratio increases with
m and at m=2k is (2k−2)! / (2^(k−1) k!). This starts at 1 for k=3
and grows by a factor (2k)(2k−1)/(2(k+1)) at each step. This proves the claim.

The symmetry premise includes all entries crossing the boundary of U.
A symmetric principal submatrix alone does not justify equivariance.
The result leaves arbitrary asymmetric dense transitions open. No
priority or independent review is claimed.
