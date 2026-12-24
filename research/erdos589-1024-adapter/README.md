# Phelps–Rödl for Erdős 1024 and the comparison with 589

Write L(n) for the minimum independence number of a linear triple system
on n vertices, and g(n) for the guaranteed general-position subset size
of n points in the plane with no four collinear.

* `Erdos589Adapter.erdos_1024_lower` proves √(n log n) = O(L(n)).
* `Erdos589Adapter.linear_le_planar` proves L(n) ≤ g(n) for every natural
  n, including zero. Label the points by Fin n and pull their collinear
  triples back along this labeling. The no-four condition implies
  linearity. Map an independent set of size L(n) back to the points.
* `worst_case` and `guaranteed` witness both sides of the finite extremum.
  The empty family is always admissible. A maximizer of the deficit
  n − α(H) realizes L(n), since α(H) ≤ n.

Choose the constants of Duke–Lefmann–Rödl **once on ℕ**, before n is
quantified. Relabel Fin n into ℕ, preserving intersections, degrees and
independent sets. Use d = n in the degree theorem. For n ≥ 1 this gives
√(log n / n) · n = √(n log n) exactly. The older half-degree estimate
in Erdos589Adapter.lean is still available separately.

## Reproduction

Run `lake exe cache get` and `bash verify.sh` in this directory with
Lean v4.36.0. The script fetches four pinned Apache-2.0 sources into
.lake/sources, checks the bridge files with warnings as errors, audits
the named declarations, runs leanchecker and exercises the finite controls.

* [Gonzalo Olivares Velázquez, lean-aportes](https://github.com/GurdjieffTrader/lean-aportes/tree/2da8a33b0fae7b4f896e24e275fbebf557ee4403/LeanAportes/Furedi589)
  supplies linear_indep, colSys_linear and the Füredi lower bound.
  We import Solution with its copy of g, and never import Challenge.
* [Formal Conjectures](https://github.com/google-deepmind/formal-conjectures/blob/51d7a0b5e7a2eb5d4bfdccd1d7600adb05382079/FormalConjecturesForMathlib/Combinatorics/Hypergraph/Extremal.lean)
  supplies the actual linearIndependenceNumber definition and its dependencies.

## Upper bound by counting linear packings

`Erdos1024.erdos_1024` proves L(n) = Θ(√(n log n)). Both estimates are
classical. The upper estimate concerns L(n) only. The exact order of
g(n) remains open.

For n positive put x = 1/(3n). For a set A of allowed triples, let Z(A)
sum x raised to the number of edges over all linear subfamilies of A.
The empty family contributes 1. On adding a fresh triple e,

    Z(A ∪ {e}) = Z(A) + x Z(B),

where B deletes the triples meeting e in at least two vertices. There
are at most 3n deletions, by choosing a pair from e and a third vertex.
Each insertion increases Z by at most a factor 1+x. Thus Z(A) ≤
(1+x)^(3n) Z(B) ≤ 3 Z(B). The same identity now gives a lower factor
1+1/(9n) for every insertion.

A fixed k-set is independent exactly when all its triples are absent.
Consequently some linear family has independence number below k whenever

    choose(n,k) < (1+1/(9n))^choose(k,3).

Otherwise the sum of the weights of the avoiding families over all
k-sets would be both at least and strictly below the total weight.
For n ≥ 3 take k = floor(32 √(n log n)) + 1. Use choose(k,3) ≥ k³/48,
log(1+1/(9n)) ≥ 1/(10n), and choose(n,k) ≤ n^k. This yields the
explicit bound in `small_independence` without divisibility restrictions.

The answer and theorem statement in Erdos1024.lean are copied from
the pinned FC problem modulo metadata. The upper argument is independent
of the existing [plby formalization](https://github.com/plby/lean-proofs/blob/main/ErdosProblems/Erdos1024.md).
No priority claim.

## Füredi’s sublinear upper bound for Erdős 589

`Erdos589.erdos_589.variants.sublinear` proves g(n) = o(n). This is the
classical Füredi variant. The sharper Balogh–Solymosi exponent and the
exact order are outside this result.

### The projection argument

Take the words of length d over the digits 0 through k−1. Choose a linear
coordinate x that separates the words. For each ordered triple a,b,c of
distinct words, x determines the only possible affine parameter t for
c to lie on the line through a and b. Choose y to detect every nonzero
residual t(b−a)+a−c. Hence a projected triple is collinear only when its
original words are. On a line through two different words, any digit on
which they differ determines the parameter uniquely. There are at most k
points on that line. Combinatorial lines survive by linearity.

Both coordinates can be chosen integral. To keep a functional nonzero
on a list of M nonzero vectors, add one coordinate at a time. Each test
with a nonzero entry rules out one coefficient, so one of 0 through M
works. Previously detected vectors with zero entry stay detected.
For N = k^d words, at most N³ tests suffice per coordinate. The resulting
points lie in the integer square with coordinates from 0 through d k N³.

### The density argument

For k ≥ 2 and ε > 0, `density_configuration` works for every integer

    n ≥ k ^ ack(4 k, k + ceil(k / ε)).

Use d = floor(log base k of n) + 1, so n < N ≤ k n. Restrict the
projected grid to any n words. Every subset of size at least ε n has
density at least ε/k in the whole grid. Density Hales–Jewett supplies
k collinear points. Taking k = 3 proves the sublinear variant.

The density input comes from Gabriel Dahia's Apache-2.0 repositories
[DensityHalesJewett](https://github.com/gdahia/DensityHalesJewett/tree/3c6da9d0aadb653d44410ead321f86ca1e2b5b57)
and [ShelahHalesJewett](https://github.com/gdahia/ShelahHalesJewett/tree/ff6a03d77a4933514d47e7dac3f5a631493508e3).
The build imports DensityHalesJewett.Main directly.

## Why the ternary construction cannot give a power saving

The following results restrict candidate upper-bound constructions for
Erdős 589. They do not improve the known bounds on g itself.

Write α(S) for the largest size of a general-position subset of S.
A collinear triple has height at most H if it can be ordered as x,y,z
with p x + q z = (p+q) y for positive integers p,q with p+q ≤ H.
Triples with irrational gap ratio have infinite height.

* `ternary_barrier` gives α(S) ≥ (3/16)n exp(−4√(log n)) for every
  n-point restriction of a ternary projection satisfying the affine
  reflection property of `project`. All its triples have height two.
* `grid_barrier` allows a growing alphabet. For every η > 0 there is
  δ > 0 such that, for all sufficiently large n, every n-point
  restriction of a faithful projection of a k-letter digit grid,
  k ≤ n^δ, has α(S) ≥ n^(1−η). The dimension is unrestricted.
* `ratio_pressure` applies to arbitrary planar sets. Fix 0 ≤ a < 1
  and ε > 0. For some δ > 0 and all sufficiently large n, if
  α(S) ≤ n^a then S contains a subset T with at least n^(1−ε) points,
  no triples of height ≤ floor(n^δ), and more than n^(3−2a−ε)
  collinear triples. No assumption on four-point lines is needed.

### Counting argument

1. Separate the real coordinates by a linear functional. To compress n
   distinct real labels, choose a scale by summing one term per ordered
   pair of different labels. Each term is an independent digit modulo
   4n divided by the corresponding difference. For a fixed pair, varying
   its digit makes the floor of the scaled difference uniform modulo 4n.
   At most n/4 directed differences hit zero for a suitable choice.
   Delete their first endpoints. Any bucket collision would have caused
   a hit in at least one direction.
2. Average translates of a doubled progression-free set of integers.
   Common parity removes the one-unit rounding error of a midpoint.
   This gives a Komlós–Sulyok–Szemerédi type transfer with factor 3/16
   for arbitrary real labels. Mathlib supplies Behrend's Roth bound.
3. For all ratios of height ≤ H at once, encode a d-dimensional digit
   sphere with digits below k in base Hk. No carries occur in weighted
   sums. Strict convexity forces all three digits to agree at every
   coordinate. Space the labels by H to absorb rounding. When
   H²(Hk)^d ≤ n, the extracted subset has size at least
   3 k^d / (16 d k²). Choosing d large and then H as a small power of n
   gives `ratio_growth`.
4. Color the points with r colors. A triple is monochromatic with
   probability 1/r². On a midpoint-free subset, remove one point for
   each monochromatic triple. Each remaining class has size at most
   α(S). Optimizing r gives the exponent in `skew_exponent`.
   Apply this inside the high-ratio subset to obtain `ratio_pressure`.
5. In a faithful digit projection any three collinear points can be
   parameterized by three distinct digits of a single coordinate.
   Sorting those digits bounds the height by k. This proves the grid
   obstruction. In particular the previous sublinear construction is
   compatible with the obstruction because it gives no fixed power saving.

The carry control uses the three unit vectors in dimension three.
Encoding them in base two creates the spurious relation 2·1+4 = 3·2.
Base six eliminates it. The transfer and sphere arguments use classical
ideas. No priority claim is made.

## A growing alphabet with quadratic triple count

Write α(S) for the largest size of a general-position subset of S. Fix
an integer H ≥ 0. A long triple has the form {a,b,c} with three distinct
points and c = a + t(b−a) for t < −H. Thus one gap is more than H times
the other. Each unordered triple counts once.

**Cubic product.** Given any finite planar S with no four on a line,
`cubic_product` produces T with no four on a line and

* |T| = 4m|S| and at least m²|S| long triples,
* 2m α(S) ≤ α(T) ≤ 4m α(S).

Take B = 2mH+1. The 4m labels are B+i and −2B−m−i for 0 ≤ i < 2m.
Use the points (x,x³) at these labels. For 0 ≤ i,j < m take
x = B+i, y = B+m+j and z = −x−y. The three labels are in disjoint
blocks and recover i,j. The secant of x,y meets the cubic again at z
because the cubic equation for the intersection has no quadratic term.
The gap x−z exceeds H(y−x). No secant contains four distinct points.

Form the Cartesian product with S, then project by the linear map
from `project`, which reflects all affine incidences on these points.
On a line, a varying coordinate is injective. Thus either the cubic
or the seed rules out four points. Counting by cubic label proves
the upper bound. For the lower bound, use only the 2m positive labels
and a general-position subset of S. Three distinct positive labels
cannot sum to zero. This identifies the loss in trying to iterate the
construction. At most a factor of two in independent-set density can
be saved per application, however large m and H are.

**All sizes.** For each ε > 0, `dense_long_triples` gives C > 0 such
that for every sufficiently large n and every H the same n-point
configuration has no four on a line, α < εn and ≥ n²/C long triples.
Choose a 2d-point density Hales–Jewett seed at density ε/4. Put
m = ⌊n/(8d)⌋+1 and retain the entire product on d of the seed points.
Pad to n within the full product. The retained part alone gives
m²d ≥ n²/(64d) witnesses. The dependence of d on ε precludes
deducing a fixed power saving from this argument.

## A sufficient count for an upper bound on g

For N ambient planar points let Q count collinear four-sets and I_t
count general-position t-sets. For t > 0 and n ≤ l ≤ N,
`sample_upper` proves g(n) < t if

    Q binom(N−4,l−4) + I_t binom(N−t,l−t) < binom(N,l) (l+1−n).

Subtractions in this formula are natural-number subtractions. When
l < k the corresponding term with k = 4 or k = t is a safe overcount.
Sum the cost over all l-point samples, charging one deletion per
contained forbidden set. Some sample costs at most l−n. Hitting
each forbidden set leaves at least n points, and thinning preserves
both exclusions. Equality fails for four collinear points with
n = l = 4 and t = 3. The remaining task for this route is to bound
I_t and Q simultaneously at an improving scale. A global count of
triples does not supply that estimate. No priority claim is made.

## Three-dimensional sampling

`Erdos589.projected_counts` uses a single incidence-reflecting projection of
the integer cube [0,k)³ for both terms in the sampling test. For k ≥ 1,

    N = k³,    Q ≤ 3375 k⁶ (1 + floor(log₂ k)),    I_t ≤ |escapes k t|.

Here `escapes k t` consists of t-subsets of the original cube containing
no three distinct collinear points. An escaping subset of the projected
points pulls back to such a subset because the projection is linear.

For a collinear four-set choose an anchor a and a second point b. Among
the integer vectors parallel to b−a, project onto one nonconstant
coordinate. The result is a subgroup of the integers, so lifting its
generator gives an integer vector u generating every displacement.
Using b−a itself can skip intermediate points. Pick s a power of two
with s ≤ max |uᵢ| < 2s. The three remaining points are a+rᵢu with
|rᵢ| ≤ k/s. Per scale there are at most k³ anchors, (5s)³ direction
codes and (3k/s)³ step codes. Decoding covers all four-sets, including
those on lines longer than four. Overcounting is harmless.

`Erdos589.grid_sample` takes 2n points without replacement. When
2nr ≤ k³, each required point reduces the number of candidate samples
by a factor of at least r. If Q < nr⁴ and |escapes k t| ≤ rᵗ, the
mean number of deletions is strictly below n+1. Hence g(n) < t
for n ≥ 2, 1 ≤ t ≤ 2n and r ≥ 1 under the stated grid budget.

`Erdos589.cube_cover_upper` takes k = 2mh, n = m²h and r = 4mh².
It suffices that 3375(1 + floor(log₂ k)) < 4h³ and that every escaping
t-set lies in one of at most 2ᵗ containers of size at most c, with
2ᵗ binom(c,t) ≤ rᵗ. Here m ≥ 2, h ≥ 1 and 1 ≤ t ≤ 2n. This leaves
an explicit combinatorial cover to construct. The estimates above
do not establish a new exponent for g.

## Why the cube count stops at five sixths

Write E(k,t) for the number of general-position t-subsets of [0,k)³.
`Grid.grid_barrier_five_sixths` proves that the numerical hypotheses of
`grid_sample`, including E(k,t) ≤ rᵗ, force n⁵ < 50,000,000 t⁶.
For 4t ≤ n, `Grid.grid_log_barrier` gives the stronger inequality

    (1 + floor(log₂ k)) n⁵ < 50,000,000 t⁶.

`Grid.cover_barrier` applies this directly to the cover and binomial
budget in `cube_cover_upper`. A better enumeration of the same escaping
sets cannot give an exponent below 5/6 through that criterion.

**Proof.** Use the modular paraboloid construction from the
supersaturation problem in [Oliver Roche-Newton, A general-position
problem for planar line arrangements](https://arxiv.org/abs/2607.25742).
For every odd prime p, take a nonsquare d and color each point by
x²−dy²−z modulo p. Every subset S of one color has at most

    25000 |S| floor(k/p)³

collinear triples. Indeed, use an integer line direction u with a
nonzero component modulo p. Substituting a+mu into the color equation
gives m(Am+B) = 0. If A vanishes, the nonsquare condition makes u
vertical modulo p, so B is nonzero. There are at most two possible
residues of m. A triple forces two equal residues, hence
max |uᵢ| ≤ k/p. For directions at scale s there are O(s³) choices
and O((k/(ps))²) choices of the two step numbers after fixing an
anchor. Summing powers of two costs a geometric series.

If p(2rt) ≤ k³, take 2rt points from a single color. When
50000 floor(k/p)³ < r², sampling 2t points and charging one deletion
per triple would leave t independent points even after also charging
one deletion per escaping t-set, provided E(k,t) ≤ rᵗ. This is
impossible. Bertrand's postulate supplies p on the required scale.
The numerical four-set budget forces r² > 13500(1+floor(log₂ k))n.
Combining these inequalities gives the obstruction.

### After arbitrary deletions

Draw a uniform 2n-subset U of the k³ words without replacement. Call
it successful if **some** n-subset T of U contains no escaping t-set.
This lets the selection of T depend on the entire sample and even
drops the no-four constraint. For 1 ≤ t, 8t ≤ n and 2n ≤ k³,
`Grid.thinning_tail` proves the exact counting form of

    Pr[success] ≤ 25,600,000 t³ / (n k³).

Take n/(4t) < p ≤ n/(2t) prime and use every color at once. Remove
one word from each monochromatic triple in T. Each remaining color
class is independent and therefore has fewer than t words. At least
n/2 monochromatic triples must have appeared in U. Sum this cost
over the successful U and bound it by the count over all samples.
A fixed triple appears in at most a (2n/k³)³ fraction of them.
The bound on triples in each color gives the result.

In particular if k³ ≥ n^(3/2), then for t ≤ n^(5/6−δ) and δ > 0
the success probability is at most 25,600,000 n^(−3δ) for large n.
`Grid.thinning_barrier` gives the squared integer inequality. This
obstruction applies to uniform sampling followed by arbitrary thinning
and survives projections that reflect collinearities. It leaves open
exceptional samples, other distributions and the general planar problem.
No priority claim is made.

**Disjoint deletions.** In fact `Grid.thinning_power` gives, for every
integer j ≥ 0 with 12j ≤ n, assuming also 4n ≤ k³,

    Pr[success] ≤ (409,600,000 t³ / (n k³))ʲ.

At step i, keep samples of size 2n−3i still containing a witness
of size at least n−3i. That witness forces at least n−3i−pt ≥ n/4
monochromatic triples. Removing any one of them leaves a sample at
step i+1. For a fixed removed triple, the remaining sample uniquely
determines its parent by reinserting that triple. Double counting
these transitions j times gives the bound. No independence between
successive deletions is needed. At k³ ≥ n^(3/2), t ≤ n^(5/6−δ),
taking j = floor(n/12) makes the upper bound exp(−Ωδ(n log n)).

## Erdős 589 via linear closure

For every n ≥ 4 and real b, `Linear.certificate_iff` proves that g(n) ≤ b
exactly when there are n distinct real abscissae x and at most n−3 rows

    (x_b − x_a)(y_c − y_a) = (x_c − x_a)(y_b − y_a)

whose common solutions force no four points onto a line, and whose
forced triples hit every index set larger than b. The variables are the
heights y. We test all implications of the rows, including triples absent
from the input. This applies to arbitrary planar sets.

* To encode a set, separate the points by a linear coordinate x. Both
  original coordinates satisfy all the rows coming from actual lines.
  Thus a forced row gives the same affine ratio in both coordinates.
  Each essential row removes a dimension. The constant heights and x
  supply two dimensions. If there were only two, all points would be
  collinear.
* For the converse, choose a violating height vector for each unforced
  row. Project the tuple of all these vectors by one linear functional
  avoiding the finitely many nonzero residuals. All violations survive
  simultaneously. This is why separate tests of implication suffice.

### A counting target equivalent to an upper bound

For any real scale f eventually at least one, `Linear.profile_iff` proves
that g = O(f) iff for every sufficiently large n one can choose the
abscissae and rows above with no forced four, and an integer 2 ≤ t ≤ C f(n)
for one fixed C, satisfying this test on every m-point restriction, m ≥ 4t.

After erasing any m unordered triples, at least m³/(16t²) forced triples
remain. Erasure is performed **after** taking closure. At m = n this
includes erasing all input triples.

Indeed, if every t-set contains a triple, a uniform 2t-subset of the
restriction must contain at least t triples by one-point deletion.
Each triple occurs with probability at most (2t/m)³. This gives m³/(8t²)
before erasure, at least 2m. Conversely the test precludes a triple-free
4t-set. The constant loss is absorbed by Big O.

`Linear.below_five_sixths_iff` specializes the test to powers below 5/6.
`Linear.matching_iff` combines the finite reduction with the imported
Füredi lower bound at √(n log n). The requisite families of rows at
either scale remain to be constructed.

## A logarithmic test for the order of g

Let e(U) count the unordered collinear triples inside U. For a positive real
t, write `Book.Fits n t` if some n-point planar set with no four collinear
satisfies the following inequality for **every** subset U of size m.

    m³ log(m/t) ≤ t² max(e(U) − m, 0).

The logarithm is natural. At m = 0 Lean uses log 0 = 0. For m ≤ t the
inequality is automatic. Subtraction discards up to m triples after counting.
No unspecified constants occur in the test.

`Book.sandwich` gives a single absolute K for every n ≥ 4 and t > 0.

    K g(n) ≤ t   ⇒   Fits n t   ⇒   g(n) ≤ t.

The right implication tests a general-position subset. For the left one,
take a configuration attaining g(n) and suppose the test fails on U.
Put r = m/t > 1 and d = D r²(1 + log r), with D a sufficiently large
absolute constant. The failure gives 6e(U) ≤ dm. The degree sum is
3e(U), so at least half the points have degree at most d. Restriction
to those points preserves linearity and cannot increase their degrees.
Apply the imported Duke–Lefmann–Rödl bound to get at least

    (c/2) m √(log d / d) ≥ c t / (2√D)

points in general position inside U, since log d ≥ 1 + log r.
This contradicts the chosen cap for K = 1 + 2√D/c.

`Book.order_iff` gives the two-sided criterion at any eventually positive
scale f. For some fixed positive c and C, eventually the test succeeds
at C f(n) and fails at c f(n). Failure quantifies over **every** admissible
configuration. At √(n log n), the imported lower bound already supplies
that side, leaving just the existence test in `Book.matching_iff`.

`Book.large_restrictions` records a consequence if that order holds.
For every fixed δ > 0 and all sufficiently large n, a single configuration
must retain at least δ m³/(B n) triples after m erasures on every subset
of size m ≥ n^(1/2+δ), for an absolute B independent of δ. The test
down to the proposed cap remains open. Global quadratic counts alone
do not verify it.

## A strict gap above the root-log scale

**Status.** The lower bound below is a paper deduction using two external
geometric results. Lean checks the deduction from `Book.Concentration`
and leaves that geometric statement as an explicit hypothesis.
`Book.construct`, `Book.phase_cap` and `Book.obstruction` are unconditional.

### Why quadratic density is incompatible with a sublinear cap

Fix d > 0. Suppose S has n points, no four collinear, and at least d n²
unordered collinear triples. Their supporting lines are all different.
Apply [Neel Sarkar, Theorem 1.1 and the ambient-size observation following it](https://arxiv.org/html/2612.21250v1#S1)
with k = 3. For large n this gives at least β n² triples on a single
irreducible cubic, with β depending only on d. If their union U has m
points then 3β n² ≤ m(m−1)/2 by pair counting. Every vertex of U is
smooth. A line through a singular point would already spend at least
two of its three intersections there, leaving no room for two other
distinct points. Irreducibility excludes a line component.

Use the group law with a flex as origin, as in
[Green and Tao, §2 and Theorem 2.5](https://arxiv.org/pdf/1208.4714#page=15).
Every distinct collinear triple on the smooth locus sums to zero. Its
real group is a circle or a real line, possibly times a group of order
two. Project away the latter factor. In the real-line case multiply
by a positive constant small enough that the finite image has diameter
less than one, then reduce modulo one. In either case the circle map
has fibers of size at most two on U. Take representatives in [0,1)
and multiply by three. These are exactly the labels required by
`Book.Phases`, for **all** collinear triples of U, including any absent
from the selected subfamily. This proves the paper input
`Book.Concentration`.

Color the labels by [0,1), [1,2), [2,3). If three in the same interval
sum to a multiple of three, all must equal the left endpoint. Three
distinct points cannot have the same label. Hence the largest class
gives at least m/3 points in general position (`Book.phase_cap`).

### Consequence for the original extremum

At t = C √(n log n), any successful logarithmic test forces at least
n²/(4C²) triples for large n by testing S itself. But every phase-labelled
subset then has at most 3t points (`Book.obstruction`). Concentration
contradicts this for every fixed C > 0 and every sufficiently large n.
By `Book.sandwich` this gives √(n log n) = o(g(n)), not just failure of
a uniform upper bound on some subsequence. The Lean declarations
`Book.no_fit` and `Book.strict_lower` both take the geometric input above.
The correct order beyond this separation remains open.

### How close to quadratic can constructions get?

For **any** natural-valued L(n) tending to infinity, `Book.construct`
provides a single r(n) tending to infinity such that for every sufficiently
large n and every integer gap parameter H ≥ 0, there exists an n-point
configuration with no four collinear, satisfying the logarithmic test
on every subset at t = n/(r(n)+1) and containing at least n²/L(n)
triples of the prescribed long-ratio type. For each fixed k, apply
`dense_long_triples` with cap fraction 1/((k+1)K), where K is the
absolute extraction constant. A failed test would violate this cap.
Eventually L pays the fixed density loss for k. Maximize over successful
k ≤ n to obtain the diagonal sequence. No power saving in t is claimed.

The unconditional inverse `Book.sparse_gain` fixes κ > 0 once. For every
A > 0 and all sufficiently large n, fewer than κ n²/A² collinear triples
in an admissible set force more than A √(n log n) points in general
position. In the other direction, `Book.vanishing` uses Concentration
to exclude every fixed positive triple density at sublinear thresholds.
The diagonal construction therefore approaches the quadratic scale
with arbitrarily slow loss, while saying nothing about a specific power
saving in the cap.
