# ProofAtlas 420 · local estimates for cubics

Research branch in Svyable/500. Original target for each transcendental real x and
each ε > 0 is infinitely many distinct real algebraic α of degree at most three
with 0 < |x − α| ≤ H(α)^(-4+ε), using the naive height of the primitive minimal
polynomial. This package proves local inequalities only. It establishes no new
universal exponent and makes no novelty claim.

## Two derivative estimates

Write P(x+t) = a + bt + ct² + gt³ with P in ℤ[X]. At the rational inflection
point r = −w/(3g), where w is the original quadratic coefficient, the integer

    J = 27g²P(r) = 27g²a − 9gbc + 2c³

is nonzero whenever g ≠ 0 and P(r) ≠ 0. Thus if 27g²|a| ≤ 1/4 and |c| ≤ 1/2,
then |gbc| ≥ 1/18. This is inflection_product_floor. For |a| ≤ C/H³,
0 < |g| ≤ H and H ≥ 108C, the first budget is automatic. In particular the
slope cap |b| ≤ H^(1−η) gives |c| ≥ H^(-2+η)/18 in this small-curvature range.
The last two substitutions are written consequences. X³ + X at zero witnesses
the need for P(r) ≠ 0.

Independently, small_curvature_floor proves that H ≥ 1, |g| ≤ H, H|a| ≤ 1/64,
|c| ≤ 1/4 and |disc| ≥ 1 imply |b| ≥ H^(-1/3)/2. Assuming the opposite first
gives |b| ≤ 1, so the four terms other than −4b³g cost at most 1/2.
There is no slope cap in this result. In the generic range |c| of order H,
the term −4ac³ can itself be of constant order. The generic slope floor uses
an explicit extra budget on the terms containing a.

## Interfaces and limits

* TaylorShadow and ThreePlusOneSplice use coefficient rows multiplied on the
  right. The determinant vanishes under the strict cross-scale budget.
  Concluding containment in a specific plane also requires three independent rows.
* HankelCube takes two zero minors as input. It does not derive their vanishing.
* IntervalCover allows touching endpoints. Its labels must be normalized by the
  caller for distinct labels to mean distinct polynomials up to sign.
* QuadraticResultant proves integrality after translation, the vanishing test,
  a linear error estimate and a cofactor inequality. A zero resultant still
  permits shared factors.
* MixedResultant expands the actual 5 by 5 determinant and uses E,D ≤ K.
  The bound 6ED²K² + 11E²K³ costs O(H^(1−2η) + H^(-3)) at the proposed
  scales. The asymptotic substitution is written. Exact degrees require
  nonzero leading coefficients for the usual resultant interpretation.
* CubicDiscriminantFold supplies the estimates above. Nonvanishing hypotheses
  remain explicit.

There is no theorem turning failure of the target into this complete packet of
hypotheses. Constructing the normalized cover, deriving the small-normal
contradiction, handling shared factors, cubic overlaps and single-witness
intervals remain separate obligations. See [Poëls, Theorem 1.1 and the paragraph
following it](https://apoels-math-u.net/pdf/Wirsing_version_ArXiv.pdf) for why
the general linear bound is a poor cubic benchmark.

## Replay

Use Lean and Mathlib v4.35.0. From this directory run `lake exe cache get`
and `bash audit.sh`. The script checks the build, declaration axioms and a
deliberately false inequality. Run `lake env leanchecker` for kernel replay.
