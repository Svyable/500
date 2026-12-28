# Erdős 539: explicit 0.76478 coefficient

At the inherited cutoff the global coefficient improves to 0.76478. For u = √log n and t = 2^s, the coefficient is 0.75999 when 2.08t ≤ u < 4t and 0.722 when 2.78t ≤ u < 3t. Tighten the log tangent, rebalance the depth and keep the exact FC definition. The transition lemma tests the scalar estimate at u = 2.04t. It limits this method only. A global coefficient below 0.76 remains open.

For every B there is m > B with the 0.75999 estimate on the whole interval [m,m²] and 0.722 on [m,2m]. Take m = ceil(exp(7.8 · 4^s)) for sufficiently large s.

Source-based adaptation of the same-author previously certified theorem:
Svyable/500@09680b6cebe115952fc173a1ac83c20d59269446, PR #495. The source
pin remains unchanged. This isolated root snapshot contains only the
consumed four proof modules and independent Challenge/Solution statements.
In the source theorem the cutoff was already chosen as ceil(exp(25000000000000));
here it is exposed in the compared theorem type. The cofactor threshold is
the exact zero-inclusive Formal Conjectures definition. The proposed
entry is a stronger explicit upper bound, not a solution of the full
multiplicative-order problem.

**Attribution:** Schmitt et al., ProofCouncil, arXiv:2607.09474v1 Appendix A,
for the classical antidiagonal strip and general separated suspension.
The explicit variable-depth K=t²V balances the positive-difference
payments and improves the previous explicit coefficient. FC definition
copied under Apache-2.0. Nistal lower side is background only.
No ProofCouncil donor code is imported. No historical priority claim.
A targeted prior-art search found no stronger explicit upper coefficient;
the source article states an unspecified C and Nistal identifies its optimum
as open. Earlier unpublished Bollobás–Leader announcement credited by the
ProofCouncil paper remains a priority caveat.

Run bash verify-comparator.sh for same-statement comparison with the
Lean, NanoDa and con-ron kernels, leanchecker replay of every proof module,
and an altered-statement negative control (the global statement is mutated to 0.76). The exact-head
workflow runs it and, separately, the official Palomar full mechanical
preflight, which does not submit or register the entry. Comparator names no
definition holes, so the FC threshold definitions are compared in full.
