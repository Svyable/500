# K₆ with a probability depending on both endpoint labels

## Certified bound

Let D₀ be the exact rational graphon density on
[efe4656](https://github.com/Svyable/500/blob/efe46563ac3e7762018d44c9460a449557b4bda6/novel/c89c-k6/QuenchCerts/Constant_89c.lean).
Units here are ordinary densities throughout this section.
The [new center](Refined.md) uses the upper endpoint of the same stationary
bracket. On each fractional branch replace this center q by

    q + r (χ₁(u)χ₂(v) + χ₂(u)χ₁(v))/2,

where u,v denote the two **u labels**, χₐ(u) = (−1)^(a·u), and r = 10⁻⁵⁴.
All other edge probabilities stay fixed. In particular the high red
probability remains one. The two endpoints use different bit positions.

* [ULabels.lean](QuenchCerts/ULabels.lean) proves symmetry, validity and a
  mixed difference of 2r on one specified soft edge. Two diagonal entries
  differ by 2r as well, excluding dependence on XOR alone.
* [TwoLabelBound.lean](QuenchCerts/TwoLabelBound.lean) proves
  **density + 10⁻¹⁰⁶ < D₀**, the limsup bound through that very graphon,
  and the corresponding strict finite bound for every n ≥ 6.
* The improvement is tiny and comes from recentering. The new scalar
  density is about 3.95068 × 10⁻¹⁰⁶ below D₀. We budget at most
  2.1 × 10⁻¹⁰⁶ for the interaction. The proof gives **no** decrease
  relative to the continuous scalar optimum.

In fact family_improves allows any symmetric table on full block labels
with entries in [−1,1] that reverse sign when bit zero of both u labels
is toggled. For amplitudes up to 3 × 10⁻¹⁶, family_beats_arifuddin also
proves the strict comparison to the exact 135935/313467 benchmark.

The key in [Mirror.lean](QuenchCerts/Mirror.lean) is a simultaneous
relabelling. Suppose a permutation maps one kernel to its reflection
through a base kernel, with entrywise change from base at most r.
For n factors, the two products differ by at most 2nr. Their sum differs
from twice the base product by at most n(n−1)r². In the induction step
the new error is the old error times a base factor plus the difference
of products times one perturbation. Pair the full six-label sample with
its image, use n = 15 for each color and divide by two. This gives the
upper error 210r² including samples with repetitions. Run verify-bound.sh
for the entire Lean proof. The following analysis is independent of it.

## Can the interaction itself help?

Here is a separate computer-assisted obstruction. Retain the reference
phases. For each of four directions choose an arbitrary symmetric 8 × 8
matrix pᵢ of low red probabilities, constant over positions and layers.
This is a 144-dimensional family. For any q in [0.43,0.44], put
fᵢ = pᵢ − q, let m be the mean of pᵢ and V the mean of fᵢ² over uniform
directions and ordered u pairs. Now scale densities by 2⁵⁵, calling the
variable count D and the scalar polynomial P. We obtain

    D ≥ P(q) + P′(q)(m−q) + 5000000000 V.

Thus q at the stationary point forces uniform probabilities for equality
with the scalar minimum. This includes the explicit interaction above.
Position-dependent tables or simultaneous phase changes are outside this
comparison. Its counting and Fourier arguments are external to Lean.

### Expansion and uniform marginals

Expand each contributing product about q for red and 1−q for blue.
Every marked position has uniform direction and uniform ordered u labels
after averaging the symmetries, even conditional on color and degree.
Indeed use the [shear](EdgeMeans.md) with arbitrary L. For an edge of
cube difference d the change to the u difference pairs with z as
the polar form of Q evaluated at (d,Lz). Since the polar form is
nondegenerate (two coordinate pairs), this realizes any u difference.
A common translation then sets either endpoint freely. Direction
permutations preserve Q and only switch split bits. Therefore the
linear part is P′(q)(m−q). Every mixed quadratic term between the
constant mode and a mean-zero mode vanishes by the same argument,
even when both directions are prescribed.

### Two marked factors

Use the orthogonal Walsh basis for symmetric tables on ordered pairs.
The constant has norm one. The other basis vectors and squared norms are

| Type | Vector at (u,v) | Squared norm |
|---|---|---:|
| D | χₐ(u)χₐ(v) | 1 |
| S | (χₜ(u)+χₜ(v))/2 | 1/2 |
| M | (χₐ(u)χᵦ(v)+χᵦ(u)χₐ(v))/2 | 1/2 |

Here all indices are nonzero, a ≠ b for M. There are 7, 7 and 21 vectors.
Translation forces equal total frequency on the two marks. At zero
frequency only D occurs besides the constant. At nonzero t the choices
are S and the three M with a+b=t. The linear group on u acts transitively
on each type, on distinct D pairs, on S,M pairs at fixed total frequency
up to moving t, and on distinct M pairs of equal total frequency.
For the last assertion the two representatives a,c together with t
are independent, so any such triple can be carried to any other.

[curvature.cpp](curvature.cpp) uses the [same reduction](README.md)
with two marked fractional factors. The product of their characters
has an 18-bit coefficient row. Reduce it against the hard equations.
A nonzero remainder averages to zero by translation in the null space.
A zero remainder gives a forced sign from the recorded right-hand sides.
Both colors have positive second-order expansion sign. For each degree
and color, the six columns for each of equal and unequal directions are
D,D identical, S,S, M,M identical, S,M, distinct M,M and distinct D,D.
The last three vanish in every row. The first three each sum over 42
ordered independent frequency pairs and use four times the product to
clear halves. Hence the divisors after accounting for squared norms are
168, 84, 84. This averaging restores the linear-group symmetry removed by
the w representatives. The v translation reduction changes no u label.
Even absolute totals fit signed 64-bit integers: per color there are
fewer than 2⁴¹ contributing samples by the scalar histogram, at most 36
marked pairs each, and at most 42 × 4 × 4 unit terms per column per pair.

For each frequency the average product of coefficients on distinct
directions lies between −1/3 and 1 times their mean square, by squaring
their sum and by Cauchy–Schwarz. The constant mode follows directly from
[the direction polynomial](verify_directions.py). Drop the convex
powers of the direction sum and blue powers above degree two. The red
quartic contributes at least −2q² times its coefficient times the mean
square. [curvature.py](curvature.py) bounds all four types using rational
interval arithmetic. Orthogonality lets us add them with weights equal
to their contributions to V.

### Controlling every higher order

For a product of degree k, each choice of at least three perturbations
has absolute expectation at most 0.57^(k−2) V. Keep two perturbations,
use twice the absolute product bounded by the sum of their squares and
bound the remaining k−2 factors by 0.57. This estimate is averaged over
all choices of marks and assignments of that degree, using the uniform
marginals above. Summing the binomial coefficients and exact histograms
costs less than 12.45 billion times V. The smallest quadratic lower bound
exceeds 19 billion times V. The script checks the stated weaker margin
and replay.sh also rejects a corrupted leading coefficient.
