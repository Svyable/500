# Erdős 539 · A lower coefficient of 1/9

For every integer n with log n ≥ 12000000⁸ + 1, every n-element set of nonnegative integers has at least

    √n exp(√(log n) / 9)

distinct reduced numerators a/gcd(a,b). Logs are natural. The theorem uses natural division, including 0/0 = 0. See [the exact Lean statement](ImprovedSolution.lean), Erdos539Sharp.erdos539_sqrtlog_lower_nine. The threshold is enormous. The exponent coefficient is explicit, with no optimality claim. The exact multiplicative order remains open.

## Proof

Write Q for the number of cofactors. First take positive integers. Their valuation vectors F have n distinct elements. The two positive parts of a difference and its negative determine that difference, so |F−F| ≤ Q². Write K=Q²/n, t=log K, s=log n. Projecting coordinates cannot increase the count of positive differences.

**Slice by support.** Apply Nistal's simultaneous compression to F and −F. It yields a downset G of size n with |G+G| ≤ Kn, whose projections are no larger than the corresponding original projections. The points 2x−ε, with ε binary on supp x and zero elsewhere, lie in G+G and recover x by rounding half upwards. Thus at least n/2 points have 2^|supp x| ≤ 2K. Among pairs of these points some sum z has at least n/(4K) representations. All first summands are distinct. Their supports lie in supp z, and any representation gives 2^|supp z| ≤ 4K². Group **first** summands by exact support. One class contains at least n/(16K³) distinct vectors on a common set of at most 1+log₂ K coordinates. Project back to F. This trades population for dimension relative to Nistal's n/(4K) on at most 2+2 log₂ K coordinates.

**Pay the orthant cost in the induction.** For d ≥ 1 put α(d)=1/2+1/(4d−2), R(m)=log(16(1+floor(log₂ m))). In Nistal's pivot induction the log geometric mean M of the two local label counts at the best pivot satisfies

    M ≥ α(d) log m − d log 2 − 32 log₂(2d) R(m).

Here is the change to the proof of his Theorem 2. For a mixed split p+q=d, p≤q, write A=α(p), B=α(q). In the inequality for (1+2A)M the two child dimension costs and the orthant cost together are (1+A+B)d log 2. Since B≤A this is at most (1+2A)d log 2. Keep that entire multiplier before dividing. The logarithmic child costs use log₂(2p)+log₂(2q)≤2 log₂ d. Their slack of 64R covers the product lemma overhead and 2R for the imbalanced split, as in Nistal's proof. The pure and small cases use only nonnegativity and the retained 32R. See common_loss_bound in SharpAlgebra and mixed_scale (namespace Erdos539Sharp), then SharpFinite. The donor's displayed dimension cost was 32d log 2.

**Combine.** The local counts on the projection are at most Q. With δ=1/(4d−2) this gives

    δ(s−3t−4) ≤ 3t+5+64 log(2d) log(96s).

The zero-dimensional case already gives s≤3t+log 16. Otherwise d≤1+3t/2 and multiplication gives

    s ≤ 18(t+2)² + 384(t+2) log(2d) log(96s).

If t+1≥√s the result is immediate. Otherwise put v=s^(1/8)≥12000000. The last term is at most 196608 v⁷ ≤ s/20 by bounding t+2, log(2d), log(96s) by 2v⁴,16v,16v² respectively. Hence s≤19(t+2)² and √s≤4.4t. Thus log Q≥s/2+√s/8.8. Erasing zero loses at most log 2 in s and retains at least 99% of √s. The spare margin gives 1/9. Take the ceiling and the supremum in the FC definition.

## Sharpness check

[Boundary.lean](Boundary.lean) rules out replacing 1+log₂ K by log₂ K at the same retention. Take {0,...,128} on one coordinate, K=257/129. Then K<2 forces the empty projection, while 16K³<129. More generally [0,M−1]^d has K=(2−1/M)^d. For fixed d and M>16·8^d every proper coordinate projection is too small. Thus the leading coefficient 1 of log₂ K cannot be lowered with a fixed additive allowance, even for any fixed polynomial retention loss (take M sufficiently large). This last family argument is on paper. No sharpness of the cubic loss or 1/9 is asserted.

## Provenance and reproduction

* Erdős (1973), Problems and results on combinatorial number theory, §5. [FC source](https://github.com/google-deepmind/formal-conjectures/blob/76f286544b817c59272a68fb4486470e08c4ffa2/FormalConjectures/ErdosProblems/539.lean). Only the threshold definitions are reproduced.
* Jaime Nistal, [paper](https://conjectures.nist.al/papers/erdos539-logarithmic-scale/paper.pdf), [Lean source](https://github.com/n1stal/conjecture-lab/tree/09e61b4b3c04bb09bb98bdc924eae7365747fcda/research/erdos539-logarithmic-scale/lean), Apache 2.0. He proved the logarithmic lower scale with 1/64000. Sharp modules are his, with modifications to SharpAlgebra and SharpReduction and truncation of SharpNumber here. Earlier work of Kitamura and the upper construction of [Schmitt et al.](https://arxiv.org/abs/2607.09474v1) are credited in his paper.
* [Svyable prior 1/64](https://github.com/Svyable/500/tree/4ab536b09c1cd4027d1d9ae2f8721eccd10d5194/research/erdos-539-sqrtlog-coefficient) supplies the final conversion and zero handling adapted here. [Upper-side comparison](https://github.com/Svyable/500/tree/ff6c511008d8de5a67429be5f0d1838e384b1f5c). Historical priority has not been established.
* Lean 4.36.0, Mathlib fc4f59e577feb1a4956671bc04ac18aaaf8cd842. Run bash ci.sh. The proof and boundary contain no admissions. Challenge is exclusively the standard Comparator statement stub, never imported by the solution. Comparator checks the full definitions with no definition holes. A negative control changes 1/9 to 1/8. This is a standalone research snapshot. No registry submission or endorsement is implied.
