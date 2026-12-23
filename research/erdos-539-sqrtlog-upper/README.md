# Erdős #539: exact order of the logarithmic correction

## Exact Lean statements

For the literal zero-inclusive cofactor threshold of Formal Conjectures,
for all sufficiently large n,

    sqrt(n) exp(sqrt(log n)/64) ≤ h(n) ≤ sqrt(n) exp(2 sqrt(log n)).

In particular:

    (log h(n) − (log n)/2) = Θ(sqrt(log n)).

The named theorem `Erdos539Sharp.erdos539_log_correction_isTheta` states this
as Mathlib's `Asymptotics.IsTheta` atTop, with no external premises.
This is **not** the exact multiplicative order of h(n), which remains open.
The logarithmic scale was already established on paper by combining
Jaime Nistal's lower bound and ProofCouncil's earlier upper construction.
The new contribution is the sharper explicit lower coefficient from the
parent PR (#432), the variable-depth upper optimization completed in Lean
with a new explicit numerical coefficient, and the literal two-sided
asymptotic statement on the same threshold.

## Book optimization on the upper side

ProofCouncil proves, for every depth k and size W, a finite family with
cardinality W^a and positive-difference cardinality ≤ C_k W^b,
where b=2^(k+1), a=2b−1, and its exact recurrence is

    C_0=6, D_0=9,
    C_(k+1)=C_k²+2D_k, D_(k+1)=2D_k².

Instead of weakening both constants to a common 27-exponential bound,
keep an invariant with U_0=6, U_(k+1)=2U_k²:

    C_k≤U_k, 2D_k≤U_k², 2U_k=12^(2^k).

This follows immediately by induction. Therefore log U_k≤2b, using
log 12≤4log 2≤4. Selecting W=1+floor(n^(1/a)) gives

    log h_+(n) ≤ (log n)/2 + (log n)/(2a) + 3b.

Here h_+ is the positive-set minimum. Restricting the class to positive
sets only increases the minimum, so this upper bound also applies to
the literal zero-inclusive threshold.

Put r=sqrt(log n). Choose the dyadic b in [r/5,2r/5].
At r≥50 we have b≥10, so 2a≥(19/5)b. The concave quadratic inequality

    (b-r/5)(2r/5-b)≥0

implies (2r−3b)(2a)≥r². Hence log n/(2a)+3b≤2r.
This is the formal upper coefficient 2, for log n≥2500. The combined
threshold uses Nistal's much larger lower-bound cutoff.

## Provenance and soundness ledger

| Claim | Status and scope |
| --- | --- |
| Positive fixed-depth family and integer encoding | Prior ProofCouncil Lean development, ported from 4.29.1 to 4.36.0 (MIT). |
| Explicit upper coefficient 2 | New numerical invariant and depth selection on the prior construction, Lean endpoint `positive_log_upper_two`. |
| Literal upper coefficient 2 | `literal_upper_two`: compares positive witness and universal zero-inclusive threshold. |
| Two-sided scale, coefficient 1/64 to 2 | `erdos539_log_scale_sharp`, all sufficiently large n. |
| Exact logarithmic order | `erdos539_log_correction_isTheta`, Mathlib IsTheta. |
| Exact multiplicative order of h(n) | **Open.** |
| First proof of logarithmic scale | Not claimed: earlier written results credited below. |

Sources:
- ProofCouncil (Schmitt et al.), [arXiv:2607.09474v1, Appendix A](https://arxiv.org/html/2607.09474v1#A1).
  Section A.2 explicitly distinguishes the then-formalized fixed-depth/exponent result from
  the written variable-depth square-root-log upper bound.
- Their public historical source [4f05fbd](https://github.com/eth-sri/proof-council/tree/4f05fbd371e53efa4edbfccd40b9b7dcd3ec3755/lean/Erdos539),
  MIT license. The nine vendored modules are recorded in PORT.md. Only
  two modules need API/instance-simplification port changes; no donor
  mathematical statement is modified.
- Jaime Nistal's [Dec 4 lower bound](https://conjectures.nist.al/results/erdos539-logarithmic-scale/),
  public Apache-2.0 source pin 09e61b4, fully rebuilt from source in the parent #432.
- Granville–Roesler, Kitamura and other preceding work as credited by the two donors.

AI-assisted. No novelty claim for the old scale itself. A preliminary
literature search did not locate a previous exact Lean composition with
these explicit coefficients; priority remains unconfirmed.
