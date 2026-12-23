# Exact nested-capacity theorem for Erdős #278

This is a standalone finite result, in the setting of choosing one residue class
per modulus. Let L>0 and let positive moduli d_0,...,d_(n-1) divide L, ordered so
that d_i divides d_j for i≤j. Repetitions are permitted. Then the maximum number
of residues covered modulo L is exactly

    min(L, sum_i L/d_i).

Thus the maximum periodic density is min(1, sum_i 1/d_i). Disjoint residue
classes exist if and only if the capacity sum is at most L, including equality.
For d_i=p^(e_i) with nondecreasing exponents e_i≤E and L=p^E, this is the
p-ary Kraft packing test. The result holds for any positive integer base.

## Book proof

A congruence class modulo d_i has L/d_i cells in the period. An arbitrary union
cannot exceed either the period size or the sum of these sizes.

Process the moduli in their divisibility order. If the union already fills the
period, stop changing it. Otherwise choose one uncovered point and use its
class modulo the next modulus. A later congruence class is wholly contained in
or disjoint from each earlier class, since the earlier modulus divides the
later one. It must be disjoint: the chosen point is uncovered. Thus it adds
its entire cardinality. This proves the exact optimum, including capacity
overflow. If the total budget is adequate to keep every cell disjoint,
the procedure realizes it; necessity is additivity of disjoint cardinalities.

The same argument needs only uniform nested finite partitions, so the Lean
theorem `nested_union_exact` is more general than residue classes. The
arithmetic adapter proves the actual cell count by an explicit bijection.
`divisor_chain_maximum`, `divisor_chain_kraft`, and `prime_power_kraft`
are the corresponding residue endpoints (given an ordered sequence extended
to a common bounded divisibility chain).

The chain premise matters: for moduli 2 and 3, every pair of chosen classes
covers exactly four out of six residues, despite a capacity sum of five.
Lean proves this control and rejects the deliberately false strengthened
claim that five are attainable.

## Scope and provenance

The Kraft argument is classical; no novelty or historical priority claim is
made. This supplies the missing local p-adic packing component in Svyable/500
#319, whose coordinate replacement mechanism and written global optimizer
criterion are separate. The full multi-prime CRT assembly and unrestricted
Erdős problem are not claimed here. See [Schroeder's Theorem A and companion](https://michaelschroeder.ai/research/Erdos278/companion)
for the coprime-disjoint optimizer and complexity context.

Lean 4.36.0, Mathlib fc4f59e577feb1a4956671bc04ac18aaaf8cd842.
All eight named audits are standard-only; warning-fatal local Lean compilation,
independent leanchecker replay, 1,407 divisor chains and 1,211,913 exact residue
assignments in normal and optimized Python all passed. AI-assisted.
