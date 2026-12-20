# ProofAtlas crosswalk

Latest official catalogue inspected: [Dec 17, 2026, v36, status 6, Neon 1](https://www.proofatlas.ai/data/open-problems/top500-v36-status-6-neon-1.json). Historical ranks in paths and PR titles are kept as aliases. Match by the exact question and its cited source; a rank is not a permanent identifier. This is an active-lane crosswalk, not a complete catalogue mirror or a solved-status file.

| Stable ID | Historical ranks | Current rank | Exact question in brief | Scope of our work and next decision |
| --- | ---: | ---: | --- | --- |
| cmt-t2 | 426 → 404 → 407 | 402 | Every finite nonempty integer tile has the mixed cyclotomic divisors specified by T2. | Catalogue: open, with solved subcases. [#19 exact independent replay](https://github.com/Svyable/500/pull/19) of Prajapati's external proof is separate evidence, not a change to the catalogue label. [#149](https://github.com/Svyable/500/pull/149) is the separate fundamental-period anchor classification, with priority and its own certification assessed separately. |
| trifference-rate | 399 → 378 | 375 | Determine the exact asymptotic rate of maximum ternary trifferent codes. | [Finite length-11 plane work](https://github.com/Svyable/500/pull/152) does not close the rate. Require exact primary source for any new exponential record before comparison. |
| heilbronn-asymptotics | 460 → 437 | 435 | Determine the asymptotic order of the best minimum triangle area among n unit-square points. | [Eleven-point local proof](../novel/460-heilbronn-11/) is neither 11-point global optimality nor the asymptotic endpoint. |
| projective-plane-nonprimepower | 320 → 300 | 297 | Existence of a finite projective plane of order 12 or another composite order not ruled out by Bruck–Ryser–Chowla. | [Order-12 arc obstruction](../novel/320-plane12/) rules out a family only, not the whole order or the full question. |
| rota-basis | 476 → 453 | 451 | For n disjoint bases of a rank-n matroid, partition their union into n transversal bases. | [Prime-successor online work](../novel/476-prime-successor/) addresses specified represented families, not the matroid apex. |
| zaremba-uniform | 482 → 458 | 456 | One absolute digit cap works for every denominator in a reduced continued fraction. | [Power-tower finite closures](https://github.com/Svyable/500/pull/110) are not a uniform all-denominator theorem. |
| ramsey-r55 | 498 | 496 | Determine the least N such that every red/blue K_N has a monochromatic K5. | [Published upper bound 46](https://arxiv.org/abs/2409.15709); exact value open in catalogue. A 45-vertex witness would decide equality. |
| matching-random-order | 499 | 497 | Determine the optimal worst-case competitive ratio for one-sided online bipartite matching under a uniform permutation in a fixed hidden graph. | A finite Bellman/Yao check and a Poisson countermodel are in the seed board. Not a related-model resolution. |

The old #498 and #499 labels in this repository mean Ramsey and random-arrival matching respectively. In the current edition, #498 means Erdős similarity and #499 means amenability of interval-exchange transformations. These are different questions.

Other branches using an old Atlas number must re-identify the exact problem before any status promotion. Erdős numbers (e.g. Erdős #460, #650, #1015) are an independent numbering system and never translated by this table.

On a new edition, compare the official exact statements and the resolved archive first. Update only confirmed rank changes and separate new proof evidence from catalogue status. Do not infer an addition, removal or resolution solely from a missing search result or a neighboring rank. Retain original labels as aliases and add the direct proof or replay citation when it changes a decision.
