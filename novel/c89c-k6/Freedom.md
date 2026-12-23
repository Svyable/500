# Both parity probabilities can vary

Keep the [hard colors, uniform labels and one split bit per vertex](README.md).
For each of the 256 undirected cube edges in the eight layers, and each
of the 64 pairs of u labels, choose **two arbitrary probabilities** in
[0,1]. The probabilities can depend on the parity of the split bits.
Their order is free, so any position-dependent reversal of phases is
included. Reversing the endpoints transposes the two tables. There are
32768 real parameters. This includes the former high-red branch at one
as a special case. Dependence on the two split bits separately, changes
to other edges and changes to the label distribution are outside the claim.

Write b₀,b₁ for the blue probabilities in the two parity classes, putting
the reference fractional branch first. Write X = b₀+b₁, Y = b₀−b₁ and
x = min(X,1). Denote the scalar minimizer by q, put s = 1−q and define

    V = mean (X−s)²,       L = mean (X−x).

Means are over all 16384 entries. In units of 2⁻⁵⁵ the comparison is

    D ≥ P(q) + 308096000 V + 2300000000 L.

Here D is the resulting monochromatic K₆ density times 2⁵⁵ and P is
the [scalar polynomial](Scalar.lean). This rules out improving the
continuous optimum in this family. In particular equality forces
X = s everywhere. The estimate alone does not classify Y at equality.

**Verification scope.** This is a computer-assisted argument.
[Cycle.lean](Cycle.lean) checks the four-edge identities.
[Four.lean](Four.lean) proves the signed cubic estimate.
[Parity.lean](Parity.lean) proves the matrix inequality including all
repeated-index terms. [Freedom.lean](Freedom.lean) proves the final
comparison in a counted model. The graphon-to-model reduction below
and in [Joint.md](Joint.md) is a written argument using external C++
counts. In particular Both.comparison takes explicit Ledger hypotheses,
the incidence bound and the count inequality. It is not an unconditional
Lean statement about graphons. No numerical upper bound changes here.

## Why clipping works

Use any q in [0.433,0.434] until the last step. Compare to a formal
reference with blue parity entries (X,0) on red-compatible tuples.
Its red fractional factor p = 1−X can be negative. We use it only in
polynomial identities. On blue-compatible tuples with at most three
soft factors use (X,0) as well. For four or more blue factors use
(x,0) instead. Each soft edge here means a within-layer pair whose
cube labels are adjacent.

For a forest, the split parities are jointly uniform. Thus only the
sum of the two probabilities matters. Every red soft cycle is a square
with no other soft edge, and its reference parity product is −1.
Both.square_change gives the actual red contribution minus the formal
one as (ΠX−ΠY)/16. This is bounded below by (Πx−ΠY)/16.

For a blue tuple with at least four soft edges first decrease both
probabilities by (X−x)/2. This is possible since |Y| ≤ x, as checked
by Both.table. The resulting probabilities are (x±Y)/2. Interpret this
as the reference (x,0) with an independent random phase reversal for
**each occurrence** of an edge, with mean sign Y/x when x > 0.
A zero factor makes the tuple contribute zero. This is an identity of
multilinear products, so the independent choices also apply when a table
entry occurs several times.

The reference blue split equations are consistent. After the reversals
they have either the same number of solutions or none. Every failure
contains a negative rectangle in a complete bipartite soft component.
Use a union bound and discard the other weights, each at most one after
clipping. The marked four-edge difference is (Πx−ΠY)/16, also checked
by Both.rectangle_change. As in [UPhase.md](UPhase.md), count completions
in units of 1/16384 given the two choices on the rectangle. Crucially,
equal u labels no longer guarantee consistency. For row equality r,
column equality c and four-label XOR zero indicator a, the bound is

    29 + 90a + 90r + 90c + 192rc.

[extensions.cpp](extensions.cpp) checks all 512 normalized anchors of
each color. Both equalities give 491, exactly one gives 119, and neither
gives 119 or 29 according to a. The red completion weight is 28(1−a).
The common placement factor remains 45, with the blue contribution
divided by 12 for four orderings and three incident faces. Indices are
sample positions even if the labels coincide.

## The face inequality

Use the notation of [Parity.lean](Parity.lean). For any real matrix F,
mass sums 1−F⁴ over its entries. Total sums one minus a fourfold product
over all row and column pairs. Aligned restricts to XOR zero. The invoice
weights these sums with the completion counts above, using rows and col
for the two possible equalities. Write R for total minus aligned on a
face, and charge for invoice(Y)−invoice(x) on one edge.

The matrix of a permutation times four minus the all-ones matrix has
operator norm four. Applied to the two vectors of row products this
bounds four times aligned by total minus the two squared-norm corrections.
For a single repeated matrix the corrections cancel one entire equality
term. The other costs at most 1/8 of total by Cauchy–Schwarz. Thus

    invoice(F) ≤ (251/4) total(F) + 192 mass(F).

The reverse estimate invoice(F) ≥ 4208 mass(F) follows by averaging
fourth powers. Combining these with reflection and |Y| ≤ x gives
the signed part of Both.parity_face. For the clipped part, the fourth
power tangent estimates of EdgeMeans give

    4(1−uvwt) ≤ Σ [1−u⁴ + (302/64)(u−s)²],

where the sum runs over the four factors. Sum this only on tuples with
nonzero XOR. Each entry occurs 56 times in its role. The result is

    (45/12)(Σ charge − 336(R(Y)−R(x))) ≤ 83250 Σ (x−s)².

The right-hand sum covers the four matrices on one face. Every entry
occurs three times among 192 faces. Since
(X−s)²−(x−s)² ≥ 0.866(X−x), the full phase budget is at most
4091904000 (V−0.866L).

## The signed reference count

Subtract P(q)+P′(q)(mean(p)−q). Here p always means 1−X, including at
clipped positions. Use [the same group histogram](EdgeMeans.md) and
the [orthogonal decomposition](Joint.md) of p−q. We detail every change
to the estimates supplying Both.Ledger.

* Degree-two pair estimates use only second moments and remain valid.
  For mixed blue triples −3 and 12 the repeated-star inequality only
  requires nonnegativity of the other factor, which holds for X.
  In the cross-layer polar calculation the leaf coefficient is exactly
  1/3 thanks to the third-layer check. Completing the square in the sum
  of the seven leaves, as in Both.polar, costs 3 on the center and 1/3
  on the leaves. Hence the cross-layer bound can use (V+2a)/7, where
  a is the exceptional mean energy. Pure blue triples retain the Jensen
  gain 1.12 M where M is the mean energy.
* For red key 3 the factors now lie in [−1,1]. Single triples no longer
  suffice. Group all four three-subsets of a common quadruple. On a
  square path these are the four equally likely choices of the omitted
  edge given three fractional factors. They have identical hard
  conditions. On a star the center and its three neighbors have independent
  uniform u labels by affine independence. The incident directions are
  a uniform three-subset of four by cube symmetry at the center. Supply
  an independent u label on the unused neighbor. In either case the
  average cubic remainder is at least −0.9 V by Both.four_triples.
  Its proof changes coordinates to the mean and three signed contrasts.
  The sum of their squares plus the squared mean is at most one.
* The remaining red triple (111) and red fourth degree each have
  count 165150720, as does blue 111. For the red triple put δᵢ=pᵢ−q.
  Its remainder is q Σᵢ<ⱼ δᵢδⱼ + δ₁δ₂δ₃. The pair sum lies between
  −1/2 and 1 times the sum of squares. The absolute cubic term is at
  most 1.434/3 times the sum of squares by averaging which factor to
  bound first. This costs at most 2.085 V from below or 2.736 V in
  absolute value. For red degree four multiply the three-factor remainder
  by the fourth factor and add q² times that last deviation times the sum
  of the other deviations. Average over the four choices. The added term
  costs at most q² V by squaring the total deviation. Blue 111 costs at
  most (17/8)0.567 V by EdgeMeans.triple, which requires only nonnegative
  inputs. Together these three classes cost less than 6.3 V per common
  count.
* Blue degrees at least four use x. All pure powers have nonnegative
  remainder about s by the same conditional Jensen argument as before.
  Mixed fourth and fifth degrees cost at most 1.6 V and 1.9 V per
  assignment, since clipping decreases squared deviations. Their linear
  terms and those of the pure powers use x instead of X. The combined
  shortfall is exactly tailSlope(s) L by uniform marginals. Both.tail_cap
  bounds the coefficient by 1200000000.

Both.reference_bound sums these estimates to at least 4400000000 V
before subtracting the linear shortfall. Deduct the phase budget and
the shortfall and set q to the stationary point from Scalar.lean.
This gives the stated comparison. The independent upper-bound proof in
QuenchCerts is unchanged.
