# One family of six-element tiles realizes every compatibility rule

Fix a finite number of vertices. Choose the integer tiles once, one per vertex, each of size six. All tile with the multiples of six. Now give any downward-closed rule on nonempty selections. There is a positive period P such that a selection passes the rule exactly when its members tile with one common complement of **least** period P. The complement may depend on the selection. All the requested periods divide a single Q chosen with the tiles.

For instance, keep the same three tiles. One period permits every pair and forbids the triple. Another permits only singletons. A third permits precisely the nonempty subsets of {1,2} and {2,3}. Choosing all proper subsets on arbitrarily many vertices gives unbounded minimal obstructions.

[Solution.lean](Solution.lean) proves this as Fixed.six_selector. Fixed.period_selector works for every size N > 1 that is not a prime power. The earlier theorem Fixed.universality chose tiles after receiving the rule. This strengthens the least-period variant of the Atlas 404/426 work. `Fixed.period_selector_translates` now also certifies distinctness up to translation, as already proved in [PR #384](https://github.com/Svyable/500/pull/384). It does not settle the general integer tiling conjectures. No priority claim.

## Proof

List all rules on the finite vertex set. For each rule use the old encoding to assign a shift per vertex, with a common divisor for permitted selections and generation of the cyclic group for forbidden ones.

Suppose the previous moduli divide M. Ask the encoder for a fresh modulus R = 1 + cMk. If a is the old shift and b the fresh one, use

    d = a + (R − 1)(a − b).

Then d agrees with a modulo M and with b modulo R. Divisibility and the generation test see only these residues. Iterate, replacing M by MR.

Build the four coordinate shifts just once over the product. In each quotient the same shifts satisfy the old coordinate identities. In particular the horizontal shift X times the selected modulus D vanishes there because X is already divisible by each of the other three factors. The old positive and negative tiling proofs now apply literally to the same integer sets with zero translation. Testing the rule allowing just one specified singleton distinguishes every two tiles by their possible least periods, so even translates cannot coincide.

## Scope and prior work · 21 December 2026

The search covered arXiv and general web results for common tiling complements, simultaneous integer tilings, universality, prescribed fundamental periods and compatibility complexes. The comparison used the order of quantifiers, tile size, and whether the period is required to be least.

* [Hu, Wang, Wang and Zhu](https://arxiv.org/abs/2611.22849) determine possible fundamental periods for a single prime-power tile. Our sizes exclude prime powers, and we ask about jointly tiling selections.
* [Fan and Kiss, §3](https://arxiv.org/pdf/2612.15147#page=8) study common tiling complements under positive-definite tiling hypotheses in cyclic groups. They also give a pair with a common positive-definite complement and no ordinary common complement. The family here always has a common lattice complement. Specifying its least period is essential to the obstruction.
* [Kolountzakis and Matolcsi](https://arxiv.org/abs/math/0406127) ask about a common Fourier spectrum for tiling complements. Our predicate named Spectrum records existence of a common complement at a given least period. It has no Fourier condition.
* The closest construction located is the [earlier fixed-size proof](https://github.com/Svyable/500/blob/56b12e578647aabd9c1009f68633f4960a549388/novel/404-universality/Solution.lean). It already supplies the difficult tiling obstruction. The additional argument combines all encodings by congruences and projects a single coordinate system to each divisor. Listing all rules and taking a common multiple are elementary once that simultaneous construction works.

On Dec 24 we compared [Hu–Li–Wang–Wang–Wu–Zhu, arXiv:2609.14026v2](https://arxiv.org/abs/2609.14026v2): Theorem 1.1 settles T2, and Corollary 1.4 bounds the least attainable period of a single tile by twice its diameter. Neither asserts the fixed-family, every-downward-rule common-least-period selector stated here. This is a distinction of mathematical scope, not a priority claim. No external match for these quantifiers was located in this search. The contribution may be a short consequence of other constructions. Priority and external review remain open.

## Reproduce

Use Linux with bubblewrap and the pinned Lean toolchain. Run `bash verify.sh` from the standalone package. It audits the proof, replays the kernel and compares all three statements with NanoDa and con-ron enabled. Only the three statement slots in Challenge contain deliberate placeholders. Solution imports Init alone.

[Source and proof note](https://github.com/Svyable/500/tree/10e2ee3ee634760011e3f598e3a3d77fca379f2f/novel/404-universality). Sven Hardy Benson directed the research. ChatGPT contributed the construction, proof, tests and documentation. Apache-2.0.

This unique Comparator filename establishes a separate Palomar registration identity; all Lean source blobs are unchanged. The immutable snapshot must not be merged into main.
