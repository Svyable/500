# Erdős #738: finite-to-infinite compactness bridge

This draft checks the implication from the finite Gyárfás–Sumner theorem to the exact [Formal Conjectures statement](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/738.lean). It does not claim a new solution of Gyárfás–Sumner or an independently replayed end-to-end proof of #738.

For an infinite triangle-free counterexample, the finite theorem supplies one color bound for every finite induced vertex restriction. Restrict each coloring further to the corresponding finite subgraph, then use Mathlib's finite-target homomorphism compactness to color the original graph.

- `Compactness.lean`: checked on Lean 4.33.1, with warnings fatal, zero admissions, and only `propext`, `Classical.choice`, and `Quot.sound` for `erdos738_bridge`.
- Donor: Hodor, Illingworth, Micek and Steiner, [`GS.gyarfas_sumner` at 403d60e](https://github.com/RaphaelSteiner21/gyarfas-sumner/blob/403d60e417e1c7c0c7c25b18bb2e7962ab4c2104/Solution.lean), registered as PALOMAR-2026-12-16-000053. No donor source is copied.
- Remaining check: independently recompile the donor on its own toolchain and audit the composed declaration. From this directory, run `bash replay.sh` in an environment with Git and Elan. The script prepares an isolated temporary checkout and does not modify either remote repo. The composed replay has not yet run.
