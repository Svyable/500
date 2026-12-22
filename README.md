# Alternating stretches of the six-demand block

[Catalogue 95a](https://teorth.github.io/optimizationproblems/constants/95a.html) asks for a bound uniform in the split sequence. This result classifies a family, leaving that universal problem open. The 9/8 bound is prior work of Maks23 and others. [Karl Däubel's comment](https://github.com/google-deepmind/alphaevolve_repository_of_problems/issues/12#issuecomment-6147523981) supplies two copies of the seed block and the one-copy optimum.

## Statement

Use units of 1/16. In each copy of

    (4,4) (5,11) (12,2) (8,8) (2,12) (11,5)

replace each of positions 2, 4 and 6 independently by any odd alternating run of the pair and its swap, starting with the original pair. For any positive number of copies, even with different stretches in each copy, the least possible maximum absolute prefix sum minus suffix sum is **18 for even copy count, 14 for odd**. Thus every even length at least 12 admits a 9/8 example with all splits strictly positive, by stretching just one position of two copies.

[Solution.lean](Solution.lean) proves this as `RingParity.exactParity`. Each entry chooses either −u or v. Every cut is included. The cuts outside the list repeat the last cut. Integrality loses nothing for these inputs since every discrepancy is an integer in the chosen units. The result concerns the sequence formulation only.

## Proof

Start at the negative of the total chosen sum and take steps twice the chosen entries. The ordinates are exactly the cut differences, and the endpoints are negatives. Every stretched run has the original two possible displacements modulo 32. The next possibilities have magnitude at least 42, too large in a strip of width 36. Conversely retracing any step realizes the longer run.

Below 18, each block preserves residue modulo 4. Opposite endpoints therefore force even ordinates at block boundaries. Give absolute ordinates 4, 8, {0,16}, {2,6}, {10,12,14} ranks 4 through 0 respectively. The six-step check proves that a block either drops rank or reverses a nonzero sign. Negating preserves rank, so an even positive number of blocks cannot work. Below 14 the only even transitions start at absolute value 2 and end at 10. These cannot close or concatenate.

At width bound 14 one can alternate 12 and −12. At 18 start with 12 → 16 → −12, then insert any number of two-block returns. This proves attainment on both sides.


## Snapshot and replay

The [original development](https://github.com/Svyable/500/tree/e60bb537260943387605fbe5ad4312b869f65f4e/research/ring-parity) includes an axiom audit and a negative test. This stand-alone snapshot uses Lean 4.36.0 with no external dependencies. Run `lake build` and `lake comparator` with Bubblewrap available. The compared statements are at the end of Challenge.lean. To keep both modules free of admissions, the Challenge includes the same proof argument under helper names. Comparator checks the statement match and the Solution proof. These are two presentations of one argument.

The snapshot is intended for review. It carries no claim of registry acceptance or priority. Codex developed the proof and Lean implementation at the request of the repository maintainer. See formalization.yaml for provenance.
