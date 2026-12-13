# Atlas #426 — Coven–Meyerowitz T2 necessity

**Status: PURE as verified transport — independent exact-head replay PASS (runs 49146001984, 49146004630 at e723145), statement alignment and axiom audit pass.** Donor mathematics and priority are Jitendra Prajapati's (arXiv:2609.22280); this is verification/transport of a prior claim, not a new proof priority claim, and no external specialist acceptance is claimed.

## Exact target

For every nonempty finite signed integer tile F, with a single set C such that every integer t has exactly one pair (a,b) in F × C with a+b=t, normalize F by its minimum. For every nonempty finite family S of distinct prime labels and positive exponents e(q), if each cyclotomic polynomial Φ_(q^e(q)) divides the normalized integer mask, their mixed cyclotomic Φ_(∏ q^e(q)) divides the same mask. No period or cardinality premise.

## Sources and status

- [ProofAtlas December 5, 2026 edition](https://www.proofatlas.ai/open-problems/) rank 426: open with solved subcases.
- [Łaba–Londner, Inventiones 2023](https://doi.org/10.1007/s00222-022-01169-y): squared periods of three distinct odd primes.
- [Splitting for Integer Tilings, 2025](https://doi.org/10.1093/imrn/rnaf090): further families, general T2 open at publication.
- [Prajapati, arXiv:2609.22280, September 12, 2026](https://arxiv.org/abs/2609.22280): unrestricted T2 necessity claim.
- [Tao, 2011 notes](https://terrytao.wordpress.com/2011/11/19/some-notes-on-the-coven-meyerowitz-conjecture/): stripe partition antecedents.
- Donor: [infinityscroll/coven-meyerowitz-t2 at pinned commit](https://github.com/infinityscroll/coven-meyerowitz-t2/tree/46d697305f341e62fa11aa3f5deee20bbf3e4914); [public exact-head replay success](https://github.com/infinityscroll/coven-meyerowitz-t2/actions/runs/34721456576). That run covers T2 and the later full characterization. This branch focuses on T2, the Atlas target.
- Pins: Lean 4.23.0, Mathlib 37df177aaa770670452312393d4e84aaad56e7b6.

## Bridge ledger

1. `Atlas426.uniqueCover_sum` (AtlasUniqueCover.lean): explicit unique pair → nonnegative complement convolution = 1. Independently checked on Lean 4.33.1 / existing Mathlib checkout, exit 0 and exactly propext, Classical.choice, Quot.sound; no donor imports. The pinned 4.23.0 check is separate.
2. Donor `FullCovenMeyerowitz.finite_integer_tiling_T2`: convolution → unrestricted minimum-normalized T2. Its source type and exact-head donor workflow were inspected. All-phase lower tilings, primary allocation, periodic descent and strong induction are donor mathematics, credited to Jitendra Prajapati.
3. `Atlas426.exact_atlas426` (Atlas426.lean): combines (1) and (2), expanding PolynomialT2 and selectedOrder; uses literal signed pairs and actual integer polynomials. **Independent full closure replay PASS**: all 35 T2 modules rebuilt from cleared outputs at donor pin 46d6973, both endpoints standard-three axioms only.

Run `bash novel/426-coven-meyerowitz/check.sh /path/to/pinned/donor` after fetching the donor's pinned Mathlib cache. The workflow fetches a detached donor at the exact SHA, checks the Mathlib pin and source manifests, clears authored build outputs, rebuilds all 35 T2 mathematical modules and two donor audit suites plus the literal cyclic probe, compiles both new modules, and fails on nonstandard endpoint axioms or a missing report. Mathlib cache and Lean kernel are trusted; this is not a from-source reconstruction of Mathlib or a separate implementation of the kernel. Source-level alignment with the Atlas statement is explicit, but no external expert acceptance is claimed.

License boundary: the donor's CC BY 4.0 notice explicitly covers only its manuscript, not the frozen Lean files. No donor source is copied into this repository. The CI downloads the public pinned source for verification; new local adapter is independently authored. Do not redistribute donor Lean files or submit them upstream without appropriate license/permission.

No Palomar or Formal Conjectures submission is made here.

## Reverse semantic closure (second attack)

The donor-free bridge now proves the **equivalence** of literal unique-pair tilings and existence of an exact nonnegative-integer convolution. Every such convolution forces the finite tile to be nonempty and every complement value globally to be zero or one: for any z choose a tile point a and evaluate the convolution at z+a. Removing the term corresponding to a shows c(z) ≤ 1. Two competing representations would contribute two unit terms, contradicting the same convolution equation.

New audited Lean declarations: `convolution_nonempty`, `convolution_boolean`, `convolution_uniqueCover`, `uniqueCover_iff_convolution`, `singleton_uniqueCover`, `empty_not_uniqueCover`. These and the existing forward bridge compiled locally with Lean 4.33.1 against the existing Mathlib checkout, exit 0; all seven report exactly propext, Classical.choice, Quot.sound. Signed singletons are positive boundary probes and the empty tile is a negative probe.

`exact_atlas426_of_cover` removes the externally supplied nonemptiness witness from the final T2 endpoint by deriving it directly from the actual tiling hypothesis. Its pinned-donor compilation and axiom audit PASS in the same replay. The replay requires reports for all seven donor-free declarations and both full endpoints, rejecting missing reports and unexpected axioms.
