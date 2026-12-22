# Two layers determine the weight of a fully sensitive quartic

Let f be Boolean on nine bits, of real multilinear degree at most four, zero at the origin and one on all singletons. Use the origin as the sensitive input throughout. Let A count **unordered** pairs where f vanishes, and let Z count zeros among the nine neighbors of the opposite corner. Write M for the number of ones and N for the number of nonzero degree-four coefficients.

## Results

* The opposite corner is zero and A + Z ≤ 3.
* **M = 288 − 32(A + Z)**. Thus M belongs to {192, 224, 256, 288}. Only the upper endpoint is asserted sharp here.
* The negative sum of the degree-four coefficients is **27 + A − Z**.
* **N ≥ 18 + 2A + binom(A + Z, 2)**. No sharpness claim for this inequality.

The familiar construction NAE(NAE(123), NAE(456), NAE(789)) attains M = 288. Each of its pairs and antipodal neighbors has value one. The same argument proves the known impossibility of ten fully sensitive inputs without a search.

## Nine disjoint blocks in an arbitrary cube

[Solution.lean](Solution.lean) proves the following for *any* Boolean function of real degree at most four, with any starting input and any nine pairwise disjoint blocks that each change the output individually. Record whether toggling a subfamily changes the starting value. This response function satisfies all the conclusions above, with A counting pairs whose simultaneous toggle leaves the value unchanged, and Z counting blocks whose omission from the full toggle leaves the value unchanged.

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
| FourBias.cap | [Solution.lean](Solution.lean) | At most nine inputs under full sensitivity |
| FourBias.nine | [Solution.lean](Solution.lean) | Opposite corner, weight identity and four candidate values |
| FourBias.sharpMass | [Solution.lean](Solution.lean) | Exact maximum and explicit attaining example |
| FourBias.quartic | [Solution.lean](Solution.lean) | Signed fourth difference identity and support lower bound |
| FourBias.blockDegree | [Solution.lean](Solution.lean) | Degree preservation for disjoint switches |
| FourBias.nineBlocks | [Solution.lean](Solution.lean) | Joint response, full return and quartic obstruction |
| FourBias.missedReturns | [Solution.lean](Solution.lean) | Tradeoff for failed pairs and insensitive returns |
| FourBias.disjointCap | [Solution.lean](Solution.lean) | Known block-sensitivity ceiling |

Inputs are finite supports. Degree uses real coefficients of squarefree monomials. In Lean, `pairs` counts each pair twice, `defects` is 2(A+Z), and `top` is the negative fourth difference on four-sets. The comparison is in normalized coordinates. Complementing the output changes the weight convention.


This [standalone port of the development](https://github.com/Svyable/500/tree/96f60ca60292704bb76864f77fb55133d11673b5/research/four-bias) targets Lean and Mathlib 4.35.0. The original directory contains rejection tests for a proposed weight ceiling of 287 and for repeated singleton blocks. Challenge.lean states the eight claims for comparison. Both modules include full proofs to keep the snapshot free of admissions. They share a mathematical argument. Run the following commands in a clean checkout with Bubblewrap available.

    lake exe cache get $(awk '/^public import Mathlib[.]/ {print $3}' Solution.lean)
    lake comparator

Codex developed the argument, code and exposition under the repository maintainer’s research request. This snapshot is prepared for review. No registry acceptance or independent human review is claimed.

## Context and priority


[Catalogue 37a](https://teorth.github.io/optimizationproblems/constants/37a.html) records the degree–sensitivity problem. The degree-four ceiling is prior work, including [Koshta's certificate](https://github.com/DennisKoshta/c37-degree-sensitivity-certificate), and the composed NAE example is classical. The integral Walsh method is related to the [degree-six energy approach](https://github.com/YCTS-otree/boolean-degree-six-bound) and [Correia's work](https://github.com/Toolbloxindex/solved-problems/tree/main/research/boolean-degree-block-sensitivity-b6). The candidate contributions here are the two-layer identities, sharp normalized weight bound, quartic sparsity obstruction and reverse sensitivity tradeoff. No claim of priority, classification of all extremizers, or improvement of the asymptotic exponent.
