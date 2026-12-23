# Joint comparison with the continuous scalar minimum

Use the [2048-block construction](README.md), retaining the hard colors,
uniform labels and the binary split. Each of 256 undirected cube edges
in the eight layers has an **arbitrary** 8 by 8 low-red matrix p and an
independent 8 by 8 sign table reversing the split parity. The indices
are the two u labels. Reverse an edge by transposing both tables.
The high red probability stays one. This allows 16384 real parameters
in [0,1] and 16384 bits.

Let D be 2⁵⁵ times the expected monochromatic K₆ density including
repeated labels, P the scalar count polynomial, and q its continuous
minimum point. The comparison obtained here is

    D ≥ P(q) + 260640000 V,     V = mean (p−q)².

Thus within these assumptions even simultaneous variation cannot beat
the scalar optimum. Arbitrary graphons, variable high probabilities and
changes to the hard colors are outside this conclusion. This gives no
new upper bound. The [previous numerical result](TwoLabels.md) improves
a rational endpoint by recentering.

**Verification boundary.** This is a computer-assisted argument.
[Weighted.lean](Weighted.lean) proves the arbitrary-matrix phase inequality.
[Joint.lean](Joint.lean) proves a spectral estimate, the sum over 192
faces and the aggregate lower bound under explicit count hypotheses.
[Scalar.lean](Scalar.lean) proves existence and uniqueness of the continuous
minimizer and the comparison in that counted model. The map from graphon
samples to those hypotheses below is a written proof and uses the
C++ enumeration. No Lean theorem here identifies a graphon with Counts.
Run replay.sh in the pinned workflow environment to reproduce the checks.

## Two contributions

Write q for any number in [0.433,0.434], s = 1−q, and m₀ for the mean p.
With reference phases, subtract the tangent P(q)+P′(q)(m₀−q).
We will bound the remainder below by 4500000000 V.
Changing all phases can then save at most 4239360000 V.
At the stationary point the tangent is P(q). The bound in
Joint.tangent also shows that moving the scalar x away from q costs
at least 131971153920 (x−q)² on [0,1].

### Paying for the phases

For a face, write x for the four matrices 1−p and y for their entrywise
products with the four signs. Use the two opposite vertices as rows
and the other two as columns. T sums the product of four x entries
minus the corresponding product of y entries over all 8⁴ choices of
u labels. A restricts the sum to XOR zero. For a single matrix f repeat
it on all sides and set bill(f) = 29 T + 90 A. Transposition preserves
this bill. Let E be the sum of (x−s)² over all 256 entries on the face.

Use the [extension count](UPhase.md) with the weights kept inside the sum.
Forests are unchanged by switching the split bits. On a red square
subtract the reference odd-parity sum from the even-parity sum. The
gain to red is the product of the four x entries divided by eight when
the sign product is negative. All red extensions are hard. For blue,
failure of the split equations implies a negative rectangle. On its four
edges keep the product of x entries and bound additional factors by one.
This union bound remains valid when a rectangle has no compatible extension.
The ordered-anchor multiplicities are unchanged, including division by
four for a blue rectangle and three for the faces sharing an edge.
Consequently savings are at most the sum over faces of

    (45/12) (Σ bill(f) − 336 (T−A)).

The key estimate with variable weights is Joint.weighted_matching.
For fixed rows and matching permutation π the matrix J−4π has operator
norm four since its product with its transpose is 16I. Use this first
on the signed row products, then on unsigned row products centered at
s² with the second one negated. The matching error 4A−T is at most
four times the sum of squared row-product deviations. Since
(xz−s²)² ≤ 1.33 ((x−s)²+(z−s)²), summing gives 4A−T ≤ 42.56 E.
Reflection on the signed matrices and the unsigned fourth-power estimate
give Σ T(f,f,f,f) ≤ 4T + 302 E. The latter error follows by bounding
each self product by the mean of fourth powers and using the two
fourth-order tangent bounds in EdgeMeans. These statements and the
resulting inequality Σ bill(f) − 336 (T−A) ≤ 23000 E are Lean proofs.
The sum of E over the 192 faces is 3·16384 V. This proves the claimed
phase budget.

## Reference probabilities and symmetries

Use the group sizes in [EdgeMeans.md](EdgeMeans.md), with the two
additional checks in [directions.cpp](directions.cpp). A factor is a
fractional branch selected by the reference bits in a compatible
assignment. Red factors are p and blue factors are 1−p. For each
product subtract the constant and all linear terms at q or s.
The symmetries below are applied to uniform assignments *before*
inserting the variable probabilities. Each incidence is uniform over
the 16384 entries, which proves the tangent formula. For structures
with distinct roles, the same assertion holds separately in each role.

Write B for the polar form of Q. In the F basis it has zero diagonal
and ones off diagonal, and is nonsingular. Use cube translations and
coordinate permutations, affine layer changes with dual changes of u,
common u translations and the [shear](EdgeMeans.md)

    v ↦ v+Lw+b,    u ↦ u+T(v)+Aw,
    T(v)·z = B(v,Lz),     (Az)·z = Q(Lz).

The phase correction is a vertex switch within each layer. On a
specified layer choose b to fix its v labels. T can be any linear map,
so u labels on affinely independent positions there are independent
uniform variables, using the common translation as well. In particular
this applies to a star with distinct directions. In two specified
layers the v origins can be translated independently.

Decompose f = p−q orthogonally on each edge into its constant, its two
centered one-endpoint functions, and the remainder with both row and
column means zero. Denote their averaged squared norms by M,U,D₂,
so V = M+U+D₂. Norms on each table use the uniform probability measure.
At a uniformly chosen endpoint the row mean has squared norm M+U/2.
Use the same decomposition for −f on blue edges.

For direction d put h(v) = (−1)^B(d,v), constant on the two endpoints
of an edge. Within each layer and direction project the constant part
of f onto h as a function of edge position. Its averaged squared norm
is a ≤ M. In the two-endpoint part do the same for every coefficient
of χₗ(u+u′), l ≠ 0, where χₗ(z) = (−1)^(l·z). Sum these squared norms
to get b ≤ D₂. These five quantities are the fields of Joint.Energy.

## Pair estimates

**Red wedge.** For a random ordered pair of distinct edges at a vertex,
condition on its u label. The other labels are independent. Write rᵢ
for the four row means. The pair average is ((Σrᵢ)²−Σrᵢ²)/12.
Averaged over vertices and layers the first square contributes at least
4a before dividing by 12. Indeed average first over u. The four polar
characters hᵢ are orthogonal on vertices. A function on edges of
direction j is unchanged under translation by j, whereas hᵢ changes
sign there for i ≠ j. Thus the projection of the sum onto hᵢ comes
entirely from direction i. This proves the lower bound −(M−a+U/2)/3.

**Blue repeated edge, degree two.** The two occurrences share a vertex.
The leaf labels occupy the same position. Their u difference is invariant
under the shear and uniform on nonzero vectors conditional on being
nonzero, by the linear layer symmetry. Given the difference, the center
and first leaf are independent uniform by shear. For each nonzero Walsh
frequency the mean character of the difference is

    λ = 158104289280 / (7·41964011520).

To count it, reduce the difference-character row against the hard
equations in the [counter](directions.cpp). Outside their span the
expectation vanishes by translation in the null space. Inside, the
right-hand side fixes the sign, checked positive. Summing over the
seven frequencies makes the count invariant under the orbit reductions.
Hence the pair average is M+U/2+λ(U/2+D₂). The counter weights the
shared endpoint equally on both sides by cube translation.

**Opposite blue edges.** In one layer two distinct soft pairs must be
antipodal parallel edges. Indeed every other label must be at distance
at least three from both ends or repeat an endpoint. For keys −2 and
−3 there is an external layer since copies on the two pairs already
account for four or five vertices and another copy increases the degree.
Put S equal to the XOR of the four u labels. Projecting S onto the
difference to that external layer gives one, by the hard equations
and B(d,antipodal displacement) = 1. S is therefore uniform nonzero.
Conditionally on S, any three of these u labels are independent uniform
by shear. Only identical difference frequencies survive in the pair
product and for nonzero frequencies the multiplier is −1/7. Thus the
pair average is at least −M−D₂/7 by Cauchy–Schwarz.

### Two distinct layers

For keys 11 and 12 the marked edges are parallel by enumeration.
Take one factor per layer, choosing either copy uniformly for key 12.
Write t ≠ 0 for the layer difference, v,v′ for the edge origins in a
fixed direction d, and X,Y for the two within-edge u differences.
Layer pairs are uniform ordered distinct and origins are independently
uniform. The hard equations between the layers imply

    (−1)^(t·X) = (−1)^(t·Y) = −h(v)h(v′).

We claim the pair expectation is at least

    −C = −(V + 5a + 13b/6)/7.

First split the Walsh expansion by total frequency of the two endpoints.
Common u translation forces equal total frequencies on the two marks.
Adding an alternating matrix to A shifts the relative origins of u
by any vector perpendicular to t. Hence a nonzero total frequency must
equal t. For these terms use twice the absolute product bounded by the
two squares. Each frequency is used for just one of seven partner layers.
The marginal u pair is uniform conditional on the layer pair, by the
free choice of L and common translation with v origins averaged.

At zero total frequency the variables are X,Y. Their sum S is
perpendicular to t and **nonzero**. The counter checks that every
contributing assignment of types 11 and 12 uses a third layer. Write
t′ for its difference from the first layer and z for one of its v labels.
The cross equations give X·t′ = 1+B(d,v+z) and
Y·(t′+t) = 1+B(d,v′+z). Adding Y·t gives S·t′ = 1.
Its distribution is independent of both v origins
since the shear adds the same T(d) to X and Y. The stabilizer of t on
layers acts transitively on nonzero vectors of its dual perpendicular
space. Thus E χₗ(S) = c = −1/3 for l outside {0,t}. The value c
is common to the layer pairs for a fixed group and direction by affine
layer symmetry. With the v origins fixed we may use any L with Lt = 0,
so T(d) can be any vector perpendicular to t. It follows that

* χₗ(X)χₖ(Y) averages to zero unless k = l or k = l+t.
* For k = l the multiplier is 1 on {0,t} and c elsewhere.
* For k = l+t multiply the preceding multiplier by −h(v)h(v′).

Consequently only the position average and polar projection matter.
For position averages and l = 0, use the usual distinct-layer lower
bound −1/7 times the squared norm. For l ≠ 0 the unnormalized matrix
on layers is c(J−I)+(1−c)Pₗ, with Pₗ translation by l. On constants
its eigenvalue is 1+6c ≥ −1 and on the complement the lower bound is
−c−(1−c) = −1. Divide by seven.

For the polar projection group coordinates by the conserved index
w+l. Each group has a center at l = 0 with coefficient u and seven
leaves xᵢ. The center-leaf multiplier is −1 and the leaf-leaf
multiplier is −c = 1/3. Joint.layer_block bounds the resulting
quadratic form below by −6u²−(19/6)Σxᵢ². Dividing by seven and
combining the orthogonal components gives −C. This coupling is why
treating the position means independently of all difference characters
would give an unjustified estimate.

## Higher degrees

Use [the group table](EdgeMeans.md) with the following estimates. Every
bound is on the average residual after subtracting constant and linear
terms, per assignment of the specified class. For a triple of factors
in [0,1] with base r, EdgeMeans.triple bounds the loss by
(17/24)r times the sum of squared deviations. For degree four
EdgeMeans.quartic gives 0.4 times this sum for r ≤ 0.57.
Degree five costs at most 1.9 V on average. Indeed single out one
factor x and multiply the four-factor residual by x. The extra term
is r³(x−r) times the sum of the other deviations. Average over the
five choices and use (Σδ)² ≥ 0. The cost is at most (1.6+r³)V.

* **Pure blue powers.** Fix the layer and position data and condition
  on all u labels outside the two position classes of the soft pair.
  Within each class the remaining u samples are independent uniform on
  the same allowed set. Hard constraints between copies are automatic.
  The soft factors form a complete bipartite graph. Its conditional
  product expectation is at least the conditional single-edge mean to
  the corresponding power by Jensen on one side and then the other.
  Average over the conditioning data at fixed soft position and apply
  Jensen again. The single-edge mean there is the table mean, by the
  shear that fixes that position. Thus all these powers have nonnegative
  residual. Degrees three and four gain at least 1.12 M and 0.94 M
  respectively by factoring out (x−s)² as in EdgeMeans.md.
* **Blue −3 and 12.** The repeated pair is a two-edge star. Condition
  on all u labels except its two leaves. They have the same independent
  conditional law. For the other factor x and conditional mean y the
  product averages to xy². The residual is at least 2s(x−s)(y−s) by
  EdgeMeans.repeated. Take expectations and apply the opposite-edge
  or distinct-layer bound to one copy. With 2s ≤ 1.134 these terms
  are included in opposite and across in Joint.Counts.
* **Red 3.** The counter finds 4624220160 stars. Every remaining triple
  is three sides of a square, since the only possible soft cycles are
  isolated squares and a path of length three must close one. More
  explicitly, within a red layer all v labels are distinct and pairwise
  at distance at most two. Two disjoint edges must be opposite sides of
  a square, which admits no additional position. With three selected
  edges the possibilities are therefore a star and a square path.
  For a star condition on the center and average the independent
  leaves. The triple bound now costs at most 3·0.308(M+U/2).
* **Red square path.** The extension count in extensions.cpp makes
  the four u labels uniform subject to nonzero XOR. Reference bit choices
  do not depend on u. Given the two internal labels, the two outer
  labels are uniform off one permutation matching. Replacing them by
  independent samples costs at most (U/2+D₂)/7 on average. Indeed the
  difference is −1/7 times the matched covariance of the outer factors,
  multiplied by the middle factor in [0,1]. Bound the covariance by
  half the sum of conditional variances. Each outer factor retains
  squared row-mean deviation M+U/2. With independence restored apply
  the triple estimate to those means and the unchanged middle factor.
  This costs at most 0.308(2M+U+V).
* **Remaining classes.** Key 111 has the same count in both colors.
  Add the triple costs using q+s = 1. Apply the fourth and fifth
  estimates above to the remaining non-pure products. All constant and
  linear products have zero residual.

These are the nine grouped bounds in Joint.Counts. The red wedge and
blue repeated-edge estimates use their degree-two counts, and opposite
and across include both the corresponding degree-two terms and the
blue degree-three terms specified above. Joint.reference sums the
bounds using only nonnegativity and a ≤ M, b ≤ D₂. Joint.rigidity
then subtracts the phase budget. The conclusion is confined to the
given binary split with fixed hard edges and high branch.
