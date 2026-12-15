# Atlas 426 — spectral classification of common integer-tiling complements

**Locally certified full dependency transport, not a new proof of T2.** This stacks the merged literal unique-cover bridge from PR #19 with Jitendra Prajapati's pinned full Coven–Meyerowitz characterization. It extends the prime-cardinality and digit-tree attacks to arbitrary finite tile cardinalities. The mathematical ingredients are classical; the all-cardinality necessity of T2 is the donor's result, not ours. No discovery-priority or novelty claim.

## Exact endpoints

For a nonempty family D of finite signed integer sets, define S_A as the set of all positive prime powers s for which the integer cyclotomic polynomial Phi_s divides the mask of A translated by its minimum. The implementation uses the donor's finite degree cutoff, already proved exhaustive for nonzero masks. The empty input is totalized by an empty normalized tile; literal tilability itself excludes empty tiles.

`common_literal_spectrum_iff`: a single subset C of Z tiles Z uniquely with every A in D iff each A individually tiles Z and all S_A are equal.

`literal_pairwise_global_iff`: for every A,B in D (including self-pairs), existence of a shared literal subset complement for A,B iff existence of one complement for every member of D. D may be infinite. No cardinality, prime count, diameter or period hypothesis.

These are exact signed-pair unique representations, not bounded computations or relaxed weighted covers. The forward implication uses only exact primary ownership and periodicity. The reverse implication uses T1 and the donor's unrestricted T2 necessity plus the classical constructive sufficiency theorem.

## Bridge ledger

1. A common integer complement has a single positive period exceeding both finite supports (`common_period`). This is derived, not assumed.
2. In the resulting cyclic quotient, `common_cyclic_primary` transfers every primary divisor through the same complement; divisors outside the period are excluded by primary allocation. Thus `common_cover_spectrum` forces equality of full primary spectra.
3. `same_missing_levels` and `same_standard_complement` show the standard cyclic complement depends only on the spectrum, at any fixed period.
4. Pick an anchor B and period N = product of its primary orders. Every other tile has all its primary divisors in N. `cover_standard_at_period` applies T1 for the mass and T2 for root coverage, giving actual convolution with the SAME complement. Diameter may exceed N; no residue injectivity is assumed on the constructive side.
5. `normalize_cover_iff` transports the same complement through independent signed translations. `indicator_cover` uses the merged exact unique-pair interface, choosing the indicator once across the entire family. `common_literal_spectrum_iff` and `literal_pairwise_global_iff` close the literal endpoints.
6. `spectrum_equal_card` derives equality of tile sizes from T1; `sample_same_spectrum` checks two geometrically distinct four-point tiles with the same complement (residues 0 and 2 modulo 8).

## Prior art and dependencies

- Coven–Meyerowitz, *Tiling the integers with translates of one finite set* (1999): T1, constructive T1+T2 sufficiency.
- Łaba–Londner, [The Coven–Meyerowitz tiling conditions for 3 odd prime factors](https://link.springer.com/article/10.1007/s00222-022-01169-y), §2.4: primary ownership and standard tiling complements.
- [Integer Keller properties and the Coven–Meyerowitz conjecture](https://www.combinatorics.org/ojs/index.php/eljc/article/view/v31i4p47), §8: the standard complement is determined by the primary spectrum.
- Jitendra Prajapati, [arXiv:2609.22280](https://arxiv.org/abs/2609.22280), [pinned donor](https://github.com/infinityscroll/coven-meyerowitz-t2/tree/46d697305f341e62fa11aa3f5deee20bbf3e4914). Full characterization modules were added to the public donor after the initial T2 proof packet. The donor's [public exact-head replay](https://github.com/infinityscroll/coven-meyerowitz-t2/actions/runs/34721456576) passed.
- Our earlier [PR #19](https://github.com/Svyable/500/pull/19) independently replayed the T2 endpoint and signed pair/convolution bridge. This packet reuses its `AtlasUniqueCover.lean` source from the repository checkout.

## Verification

Local fresh donor checkout at 46d697305f341e62fa11aa3f5deee20bbf3e4914; Lean 4.23.0 (50aaf682e9b74ab92880292a25c68baa1cc81c87), Mathlib 37df177aaa770670452312393d4e84aaad56e7b6. Full donor `verify_characterization.sh` passed exit 0 (38 mathematical modules, two semantic probes, 42 guarded axiom reports). Then the earlier AtlasUniqueCover and both new modules were compiled. The two new modules passed `-DwarningAsError=true` exit 0; 15 explicit spectral reports all contain exactly propext, Classical.choice, Quot.sound. No sorry. The full dependency closure is a source rebuild against the pinned Mathlib cache, not an independent implementation of Lean's kernel. New exact-head CI is separate.

The donor license explicitly covers the manuscript, not the Lean files; donor sources are downloaded at their public pinned commit for replay, not vendored or relicensed. No Palomar/FC submission or novelty claim.

Run `bash novel/426-spectral-complements/check.sh /path/to/fresh/pinned/donor` after fetching the pinned Mathlib cache.
