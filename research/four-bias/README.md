# Two layers determine the weight of a fully sensitive quartic

Let f be Boolean on nine bits, of real multilinear degree at most four, zero at the origin and one on all singletons. Use the origin as the sensitive input throughout. Let A count **unordered** pairs where f vanishes, and let Z count zeros among the nine neighbors of the opposite corner. Write M for the number of ones and N for the number of nonzero degree-four coefficients.

## Exact support by finite enumeration

[The classification](Classification.md) gives minimum **27** and four orbits under coordinate permutation using a computer-assisted argument. The four witnesses and their inequivalence statistic are checked in Lean. Exhaustion uses a separate C++ and Python computation. The Lean lower bound is 20.

## Lean results

* The opposite corner is zero and A + Z ≤ 3.
* **M = 288 − 32(A + Z)**. Thus M belongs to {192, 224, 256, 288}. Only the upper endpoint is asserted sharp here.
* The negative sum of the degree-four coefficients is **27 + A − Z**.
* **N ≥ max(20, 18 + 2A + binom(A + Z, 2))**. See the [eleven-edge obstruction](Beyond19.md) and [support proof and restricted equality criterion](Support.md).

The familiar construction NAE(NAE(123), NAE(456), NAE(789)) attains M = 288. Each of its pairs and antipodal neighbors has value one. The same argument proves the known impossibility of ten fully sensitive inputs without a search.

## Nine disjoint blocks in an arbitrary cube

[Blocks.lean](Blocks.lean) proves the following for *any* Boolean function of real degree at most four, with any starting input and any nine pairwise disjoint blocks that each change the output individually. Record whether toggling a subfamily changes the starting value. This response function satisfies all the conclusions above, with A counting pairs whose simultaneous toggle leaves the value unchanged, and Z counting blocks whose omission from the full toggle leaves the value unchanged.

In particular, toggling all nine always restores the original output. At the new corner at least six of the same blocks are still sensitive. Every failed pair reduces the allowance for insensitive blocks by one. The number of changing subfamilies is exactly 288 − 32(A + Z) among the 512 possible subfamilies.

The proof writes every original input bit as a constant, a selector bit, or its complement. Disjointness is what makes this possible. After multiplying the factors in each monomial, repeated selector bits collapse to one. Output complementation normalizes the base point. The argument formalizes this substitution for arbitrary degree. The upper endpoint remains sharp because the singleton blocks include the nine-bit example.

## Proof

On n inputs write 8(1 − 2f) as a Walsh sum with coefficients w(S). These are integers. The multilinear coefficients are integers by induction on supports, and replacing each variable by (1 − χᵢ)/2 costs at most four powers of two. Parseval gives ∑ w² = 64. Put z = w(∅) and b = f([n]).

For level k put K = n − 2k and E = (−1)ᵏ. Summing the expansion over the two corners, their neighbors and ordered pairs of flips gives the following moments. Each sum in the left column runs over all S with k = |S|.

| Moment | Value |
| --- | --- |
| ∑ w | 8 |
| ∑ Kw | −8n |
| ∑ Ew | 8 − 16b |
| ∑ EKw | −8n + 16Z |
| ∑ K²w | 16n − 8n² + 32A |

The diagonal in the last line returns to the origin. On levels zero through four the expression

    K² + 2EK + (10−2n)K + n²−10n+22 + (10−2n)E

is 32 at zero and vanishes elsewhere. Taking moments gives

    2z = n² − 11n + 16 + 2(n−5)b + 2(A+Z).

Now (n−5−K−E)/2 takes values −3, −1, −1, 1, 1 on those five levels. Keep z² exactly and use w² ≥ ±w for every other integer coefficient. This gives

    z² + 3z + 8n + 8b ≤ 88.

For n ≥ 10 the first equation forces z ≥ 3, contradicting the inequality. For n = 9 we get z ≤ 2 and z = −1 + 4b + A + Z. Hence b = 0. The mean gives M = 32(8−z).

At n = 9 the polynomial K² − 10K + 23 + 2E is 16 at levels zero and four and zero elsewhere. Therefore the fourth-level sum is 26 − z + 2A. Fourth differences show that these Walsh coefficients equal the negatives of the quartic coefficients. Finally use the tighter integer inequality w² ≥ 3w − 2·1[w ≠ 0] at level four. This adds twice the fourth-level sum minus 2N to the left side of the energy bound. Substitution yields the stated support bound.

## Lean and scope

| Declaration | Location | Conclusion |
| --- | --- | --- |
| FourBias.cap | [Walsh.lean](Walsh.lean) | At most nine inputs under full sensitivity |
| FourBias.nine | [Walsh.lean](Walsh.lean) | Opposite corner, weight identity and four candidate values |
| FourBias.sharpMass | [Exact.lean](Exact.lean) | Exact maximum and explicit attaining example |
| FourBias.quartic | [Fourth.lean](Fourth.lean) | Signed fourth difference identity and support lower bound |
| FourBias.blockDegree | [Blocks.lean](Blocks.lean) | Degree preservation for disjoint switches |
| FourBias.nineBlocks | [Blocks.lean](Blocks.lean) | Joint response, full return and quartic obstruction |
| FourBias.missedReturns | [Blocks.lean](Blocks.lean) | Tradeoff for failed pairs and insensitive returns |
| FourBias.disjointCap | [Blocks.lean](Blocks.lean) | Known block-sensitivity ceiling |
| FourBias.improved | [Support.lean](Support.lean) | Exclude 18 via [equality](Equality.lean) and [triple parity](Links.lean) |
| FourBias.exampleCount | [Attain.lean](Attain.lean) | Kernel evaluation of the 27-term example |
| FourBias.restricted | [Classify.lean](Classify.lean) | Sharp restricted minimum and equality criterion |
| FourBias.witness | [Classify.lean](Classify.lean) | Explicit attainment under both restrictions |
| FourBias.blockSupport | [Classify.lean](Classify.lean) | Earlier bound for the response |
| FourBias.anchor | [Anchor.lean](Anchor.lean) | Existence of a clean coordinate of low cost |
| FourBias.fourProfiles | [FourProfiles.lean](FourProfiles.lean) | Four explicit 27-term examples with distinct sensitivity statistics |
| FourBias.ones9_invariant | [FourProfiles.lean](FourProfiles.lean) | Invariance under transport of sensitive flips |
| FourBias.twenty | [Twenty.lean](Twenty.lean) | At least 20 nonzero quartics |
| FourBias.blockTwenty | [Twenty.lean](Twenty.lean) | Same bound on nine disjoint sensitive blocks |

Inputs are finite supports. Degree uses real coefficients of squarefree monomials. In Lean, `pairs` counts each pair twice, `defects` is 2(A+Z), and `top` is the negative fourth difference on four-sets. The comparison is in normalized coordinates. Complementing the output changes the weight convention.

With Lean 4.35.0 and the pinned Mathlib revision, run

    lake exe cache get $(awk '/^import Mathlib\./{print $2}' Walsh.lean)
    lake env bash check.sh

The script checks all declarations with warnings fatal, audits axioms, replays all fifteen modules and rejects a weight ceiling of 287, repeated singleton blocks as disjoint, a lower bound of 28 for the example, and the assertion that the five-edge boundary fails triple parity.

## Context and priority

[Catalogue 37a](https://teorth.github.io/optimizationproblems/constants/37a.html) records the degree–sensitivity problem. The degree-four ceiling is prior work, including [Koshta's certificate](https://github.com/DennisKoshta/c37-degree-sensitivity-certificate), and the composed NAE example is classical. The integral Walsh method is related to the [degree-six energy approach](https://github.com/YCTS-otree/boolean-degree-six-bound) and [Correia's work](https://github.com/Toolbloxindex/solved-problems/tree/main/research/boolean-degree-block-sensitivity-b6). The candidate contributions here are the two-layer identities, sharp normalized weight bound and quartic sparsity obstruction. The computer-assisted classification of minimum quartic support is separate from the Lean lower bound. No claim of priority or improvement of the asymptotic exponent.
