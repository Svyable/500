# Erdős #539 — explicit coefficient improvement on Nistal's logarithmic scale

**Theorem.** Put (Q(A)=\{a/\gcd(a,b):a,b\in A\}), using the literal natural-number division of Formal Conjectures (zero allowed). For every sufficiently large (n),

    h(n) ≥ sqrt(n) exp(sqrt(log n)/64).

The earlier [Jaime Nistal theorem (December 4, 2026)](https://conjectures.nist.al/results/erdos539-logarithmic-scale/) gives the same logarithmic scale with explicit coefficient 1/64000. This refinement increases that displayed coefficient by a factor of 1000. **It is not a solution of the exact-order question, and it is not the first proof of the logarithmic scale.** The upper bound of the same scale is due to ProofCouncil (Schmitt et al., [arXiv:2607.09474, Appendix A](https://arxiv.org/abs/2607.09474)). Nistal owns the finite-dimensional growth, compression, and integer factorization argument; the present contribution retains its exact dimension estimate instead of weakening it before the last numerical step.

## The book cut

Use Nistal's notation (s=\log n, t=\log(q^2/n)). Write (d) for the dimension of the projected set (B) and (R=R(|B|)) for its logarithmic regularization. Nistal's projected size and finite-dimensional growth yield

    d ≤ 2 + 2t/log 2,
    δ_d s ≤ (α_d + 1/2)t + α_d log 4
          + 32 d log 2 + (32/log 2)log(2d) R,

where δ_d=1/(4d−2), α_d=1/2+δ_d, 1/2≤α_d≤1, and
0≤R≤log(96s) under the published hypotheses.

The structural point is to keep (d\log 2≤2\log 2+2t) instead of weakening (d) and (log 2) separately. Using log 2≥2/3, log 2≤1 and δ_d≥1/(4d) gives

    s ≤ 792(t+1)^2 + 768(t+1)log(2d)R.

If t≥sqrt(s), there is nothing to prove. Otherwise put v=s^(1/8).
The original explicit cutoff is BigS=(12,000,000)^8. Then
t+1≤2v^4, d≤8v^4, log(2d)≤16v, R≤16v². Thus the second term is at most 393216v^7 ≤ s/20. Consequently

    s ≤ 834(t+1)^2,
    sqrt(s) ≤ 29(t+1),
    t ≥ sqrt(s)/30.

Because log q=(s+t)/2, this gives a coefficient 1/60 for positive sets.
For a zero-inclusive set erase zero, transfer the logarithm via |A|≤2|A\{0}|, and use sqrt(log |A\{0}|)≥(99/100)sqrt(log |A|) at the same enormous cutoff. The resulting loss is absorbed by the difference between 1/60 and 1/64. This yields the exact statement for h(n) in the original convention.

The threshold is still astronomical (log n≥BigS+1); the improvement is in the coefficient, not a claim of useful finite-scale estimates. Priority for a stronger explicit coefficient elsewhere has not been established independently.

## Verification and provenance

- `ImprovedNumber.lean`: `scalar_sqrtlog_30`, `positive_cofactor_log_60`.
- `ImprovedSolution.lean`: `zero_inclusive_log_64`, `zero_inclusive_lower_64`, `erdos539_sqrtlog_lower_64`.
- Donor: exact source commit `09e61b4b3c04bb09bb98bdc924eae7365747fcda` of [n1stal/conjecture-lab](https://github.com/n1stal/conjecture-lab/tree/09e61b4b3c04bb09bb98bdc924eae7365747fcda/research/erdos539-logarithmic-scale/lean), Apache-2.0. The new files retain the original copyright and explicitly describe the modifications. No copied compiled artifacts.
- Lean 4.36.0 / Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`. The workflow fetches and compiles all twelve donor source modules and the new files, audits the transitive axiom sets and independently replays the final module. Local and hosted results are distinct; see the exact-head check.
- Other prior work: Granville–Roesler (positive projection), Kenta Kitamura (qualitative divergence), and ProofCouncil (exponent and upper estimate). AI-assisted.
