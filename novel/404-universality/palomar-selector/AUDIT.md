## Scope and prior work · 21 December 2026

The search covered arXiv and general web results for common tiling complements, simultaneous integer tilings, universality, prescribed fundamental periods and compatibility complexes. The comparison used the order of quantifiers, tile size, and whether the period is required to be least.

* [Hu, Wang, Wang and Zhu](https://arxiv.org/abs/2611.22849) determine possible fundamental periods for a single prime-power tile. Our sizes exclude prime powers, and we ask about jointly tiling selections.
* [Fan and Kiss, §3](https://arxiv.org/pdf/2612.15147#page=8) study common tiling complements under positive-definite tiling hypotheses in cyclic groups. They also give a pair with a common positive-definite complement and no ordinary common complement. The family here always has a common lattice complement. Specifying its least period is essential to the obstruction.
* [Kolountzakis and Matolcsi](https://arxiv.org/abs/math/0406127) ask about a common Fourier spectrum for tiling complements. Our predicate named Spectrum records existence of a common complement at a given least period. It has no Fourier condition.
* The closest construction located is the [earlier fixed-size proof](https://github.com/Svyable/500/blob/56b12e578647aabd9c1009f68633f4960a549388/novel/404-universality/Solution.lean). It already supplies the difficult tiling obstruction. The additional argument combines all encodings by congruences and projects a single coordinate system to each divisor. Listing all rules and taking a common multiple are elementary once that simultaneous construction works.

No external match for these quantifiers was located in this search. The contribution may be a short consequence of other constructions. Priority and external review remain open.

## Reproduce

Use Linux with bubblewrap and the pinned Lean toolchain. Run `bash verify.sh` from the standalone package. It audits the proof, replays the kernel and compares both statements with NanoDa and con-ron enabled. Only the two statement slots in Challenge contain deliberate placeholders. Solution imports Init alone.

[Source and proof note](https://github.com/Svyable/500/tree/10e2ee3ee634760011e3f598e3a3d77fca379f2f/novel/404-universality). Sven Hardy Benson directed the research. ChatGPT contributed the construction, proof, tests and documentation. Apache-2.0.
