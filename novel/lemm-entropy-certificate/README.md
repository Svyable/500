# Lemm finite entropy witness (classical mechanism, exact rational certification)

Source: Marius Lemm, *New counterexamples for sums-differences*, arXiv:1404.3745v2, Theorem 2.1. The seven integer points are exactly Lemm's. This package certifies the explicit rational probability weights [250,28156,224215,494758,224215,28156,250]/1,000,000.

* Difference x−y is injective, and the three projected mass ledgers are computed from the actual maps. All four distributions normalize.
* Natural-log Shannon entropy divided by the largest projected Shannon entropy is strictly greater than the exact rational 1.778988. The same witness falls short of 1.779 already on the x projection.
* The log certificate uses Mathlib's finite atanh-series lower bound and safe geometric residual, ten terms with exact dyadic range reduction. Exact arithmetic inequalities, not floating point or an unverified optimizer, certify the strict comparison.
* Ruzsa's entropy-to-cardinality type amplification (Lemm Proposition 1.1) is a separate step. This package does not assert the asymptotic sums-differences counterexample or a new Erdős #1097/#650 disproof, and does not duplicate their existing finite CRT/tensor transfers. No priority claim.

The entropy certificate can serve as an input to a future formal amplification. All numerical constants in this packet are rational.
