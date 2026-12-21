# Lean release map · 20 December 2026

[Source index](releases.tsv) · [generator](index.py) · [small-grid checks](check.py)

The snapshot covers the public main-result catalog in [openai/math](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/formalization.yaml)
and all six project roots in [anthropics/formal-math](https://github.com/anthropics/formal-math/blob/6bb031d7ecd6f25331359cd20e5d4333f389da9b/README.md).
The first has 203 source records, 299 main-result entries and 236 distinct
Comparator configuration paths. The second uses project-specific toolchains.
The two units differ. No total theorem count or independent verification
is implied. These are current snapshots, including older work. Third-party
model-assisted repos are outside this inventory. All external entries remain CLAIM.

Run `python index.py > releases.tsv` with PyYAML, or pass a local copy of
the pinned YAML as the first argument. Run `python check.py` separately.

## Changes since the 12 December board baseline

[12 December](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/formalization.yaml) has 291 main-result declarations.

[14 December](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/lean/formalization.yaml) has 293 main-result declarations.

- [`BealConjecture.beal_conjecture`](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/lean/OAI/NumberTheory/Beal/GCD.lean)
- [`OAI.NumberTheory.Beal.fermatLastTheorem`](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/lean/OAI/NumberTheory/Beal/FermatLastTheorem.lean)

[19 December](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/formalization.yaml) has 299 main-result declarations.

- [`WeierstrassCurve.Affine.Rat.weakBSD`](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/NumberTheory/BSD/WeakBSD.lean)
- [`OAI.ArithmeticGeometry.FunctionField.Comparator.birch_swinnerton_dyer`](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/AlgebraicGeometry/FunctionFieldBSD/Comparator.lean)
- [`SAV.AbVar.finite_tateShafarevich`](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/NumberTheory/ShaAV/Comparator.lean)
- [`WeierstrassCurve.Affine.Rat.finite_tateShafarevich`](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/NumberTheory/ShaFiniteness/Comparator.lean)
- [`OAI.ArithmeticGeometry.FunctionField.Comparator.tate_divisors_surface`](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/AlgebraicGeometry/FunctionFieldBSD/Comparator.lean)
- [`OAI.ArithmeticGeometry.FunctionField.Comparator.tate_divisors_surface_integral`](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/AlgebraicGeometry/FunctionFieldBSD/Comparator.lean)

Anthropic’s latest main commit in this snapshot was [2 December](https://github.com/anthropics/formal-math/commit/6bb031d7ecd6f25331359cd20e5d4333f389da9b). Its six projects predate the baseline.

## Attack order

Ranked by proximity to an existing Lean interface, measurable improvement,
and size of the remaining mathematical gap. These are independent adaptations
of proof techniques. Neither lab's project is a build dependency.

1. [Erdős 650](https://github.com/Svyable/erdos-650/pull/155).
   [Chan–He collision accounting](https://github.com/anthropics/formal-math/blob/6bb031d7ecd6f25331359cd20e5d4333f389da9b/3sum-apsp/ThreeSumApsp/Sec3/Theorem21a/ChanHe/Collisions.lean)
   separates ordered collisions from the elements that cause them. Apply that distinction
   to missing cells in the existing crossed grid. In each difference class
   at most one occupied cell survives. Charge two per hole plus the exact
   ordered collision count among holes. Keep the old bound too.
2. [Two-block trifference](../../novel/378-trifference/two-block/Density.lean).
   [OpenAI's explicit encoding](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/Algorithms/SubexponentialSAT/Encoding.lean)
   motivates checking decodability before counting codes. TwoBlock already used
   endpoint injections. Retain both repeated-symbol counts r,c and charge
   only the cells with no private endpoint to the r by c rectangle.
   For m by n alphabets of sizes at least two and q occupied cells,
   the number z of distinct corner centers satisfies q+r+c ≤ m+n+z and z ≤ rc.
   When q ≥ m+n this forces z ≥ q−m−n+4. At q=m+n−1 the union of one full
   row and column has only one center. This concerns two blocks only.
3. [Erdős 460](https://github.com/Svyable/erdos-460).
   Adapt the double count in the Chan–He file above to primes dividing
   differences of blocked offsets at a single n. First test the maximum
   reciprocal load over all bands on the same owner. An average over
   candidate moduli cannot control a prescribed owner.
4. [Erdős 30](https://github.com/Svyable/erdos-30).
   Try [separated local counts](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/Analysis/Fourier/Restriction/Sparse/Counting.lean)
   on disjoint windows of Sidon differences. The test is whether the
   mass retained after separation stays uniformly positive as N grows.
5. [Erdős 517](https://github.com/Svyable/erdos-517).
   Try the same file's density coloring on active frequency intervals.
   Require a weighted energy estimate independent of the span. Counting
   separated indices alone gives no control of coefficient mass.

## Finite regression

Across the labelled 3 by 4 and 4 by 4 unit grids there are 69,632 supports.
Of the 3,456 with distinct occupied differences, 3,210 have a strictly
smaller collision allowance under the hole bound. This compares upper
bounds alone. It does not count eliminated window profiles.
