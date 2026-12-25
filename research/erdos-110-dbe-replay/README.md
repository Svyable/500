# Erdős 110, de Bruijn–Erdős variant: replay of an existing proof

Target: `Erdos110.erdos_110.variants.de_bruijn_erdos` in google-deepmind/formal-conjectures
(main 5f2098d): if `G.chromaticNumber = ⊤` then for every `n ≥ 1` some finite subgraph has
chromatic number exactly `n`.

This is already proved in Lean by Daniel Veljjanoski,
[veljjanoski/erdos110-palomar @ 1cb8f2b](https://github.com/veljjanoski/erdos110-palomar/tree/1cb8f2b3cc84a293b58a33e96d4cbecfd22f799b)
(Apache-2.0), and linked from formal-conjectures PR #7755 (open). Nothing here re-proves it.

Credit: de Bruijn and Erdős (1951) for the compactness theorem; Mathlib's
`SimpleGraph.nonempty_hom_of_forall_finite_subgraph_hom` as its Lean form; Veljjanoski for the proof.

The workflow `.github/workflows/erdos-110-dbe-replay.yml`:
1. clones the proof at its fixed commit, scans it, builds it on its own toolchain
   (Lean 4.35.0-rc4, Mathlib v4.35.0-rc4) and runs `Audit.lean`, which restates the FC
   statement verbatim and proves it from the solution, then checks the axioms;
2. compiles the same `Solution.lean` on formal-conjectures' toolchain
   (Lean 4.36.0, Mathlib fc4f59e, FC main 5f2098d) and checks the axioms there.
