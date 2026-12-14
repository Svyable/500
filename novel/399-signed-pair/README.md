# Atlas #399 — sharp signed-coordinate certificates for complementary pairs

**Scope:** complete unconditional Lean theorem for the complementary-paired free variant. Not a resolution of the unrestricted trifference rate or T(10). Mathematical priority of the signed-coordinate formulation is unestablished.

## Statement

A ternary representative is a function from any coordinate type to Fin 3. The heavy symbol 2 stays fixed; the Boolean copy choice interchanges 0 and 1. For three representatives A,B,C, each coordinate with exactly one heavy symbol imposes a single XOR equality on the two light copy choices if that coordinate is to fail to be rainbow. Its sign is the XOR of the two light phases. Other coordinates impose no constraint.

- `all_copies_iff`: all eight choices of copies are trifferent iff the signed constraints contain opposite signs on the same edge, or all three edges forming an odd-parity triangle.
- `paired_iff`: the entire indexed pair-family is trifferent iff its heavy supports form an antichain and every triple of distinct labels has the signed obstruction above. This includes triples containing both copies of a pair.
- `three_coordinate_iff`: whenever the eight choices are trifferent, at most three coordinates suffice to certify all eight. The coordinate type and label type need not be finite.
- `two_coordinate_iff`: two specified coordinates certify all eight iff they impose contradictory parallel constraints.
- `sharp_three`, `sharp_not_two`: the representatives (2,0,0), (0,2,0), (1,0,2) require three coordinates. Two cannot suffice, even allowing repeated coordinate indices.

These are exact iff statements, not an exhaustive search with an unformalized semantic bridge. The finite signed-graph truth table is verified by kernel reduction; the arbitrary-coordinate and arbitrary-label lifts are proved in Lean.

## Provenance and novelty

Agentic Information Theory's December 7, 2026 trifferent-code attempt already gives the antichain condition for negation-closed codes, and supplies the 31-word seed; credit that source, not this lane:
https://www.gokhanmergen.com/agentic-information-theory/problems/list-decoding-zero-error-capacity.html

The signed-graph consistency mechanism itself is elementary classical parity. The candidate contribution is its exact trifference semantics, full complementary-pair characterization, and sharp three-coordinate compression, with self-contained kernel proofs. A targeted literature search found the antichain overlap but did not establish priority of the sharper statements. No donor code copied.

This generalizes the local obstruction of Svyable/500 PR #25 without cyclicity or moment hypotheses. To use it for the full size-40 problem requires a separate proof that hypothetical codes have the requisite pairing/complementarity, or a generalization to mixed multiplicities. No such proof is claimed. No Palomar/FC submission.

## Replay

Lean 4.36.0, core only. Locally replayed the exact source with warnings fatal and exit 0. The eight printed axiom reports contain only propext, Classical.choice, Quot.sound (or no axioms). Source blob b3ea4938bdd3dbcb5aea48cfbeaf895e05554032, SHA-256 f43695e9a75e7a0d08d15cb8ad5d143f69d450e7d79c93c4640f74254f72b6d5. GitHub blob matched local tested source.

Run `bash novel/399-signed-pair/check.sh` from repository root. Dedicated exact-head workflow verifies the committed source independently; do not claim CI green until it returns success.
