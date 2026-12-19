# Analytic relaxation research transfer

Status: PROPOSED / not a theorem or a verified Lean contribution.

Source: https://hexagonmath.org/api/v1/works/2612.03328v1/source?path=main.tex

Read the versioned source and independently verify its hypotheses and proof before importing any lemma. The candidate mechanism is to combine local and uniform estimates through an analytic representation of a relaxation defect. No direct implication from the source theorem is asserted.

## Repository-specific attack

For Atlas #469, investigate analytic interpolation of the inverse backscattering defect; prove the link to injectivity for smooth real compactly supported potentials. For #378 and #499, test entropy relaxation and exact dual certificates respectively. Quantum locality does not imply any of these results.

## Acceptance gate

1. Pin the exact original target and first missing implication.
2. Define the defect and prove the relaxation direction; falsify invalid lifts with small controls.
3. Establish all analytic hypotheses or abandon the interpolation route.
4. Formalize only proved ingredients; require Lean exit 0, zero sorryAx, standard axioms, independent replay and exact-head CI before claiming a theorem.
5. Attribute the source and audit novelty. Do not redistribute source text without checking its license.
