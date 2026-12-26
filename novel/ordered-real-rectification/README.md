# Order-faithful finite real additive rectification

Classical finite additive rectification (see Terence Tao, *Additive Combinatorics*, Lemma 2.4, https://www.math.cmu.edu/users/af1p/Teaching/AdditiveCombinatorics/Tao.pdf#page=5). Builds on the native finite free integer basis idea in Proof Atlas #552, but uses rounded basis values instead of an arbitrary radix assignment. No claim of historical novelty.

For each finite real pool T, any tolerance ε>0 and minimum natural scale L, there is a positive integer M≥L and an additive homomorphism on the integer span of T to ℤ approximating each t/M-scaled image within ε and strictly preserving the order of T. Specify a finite pool of integer-linear forms as T if their relative order matters. Equality is automatic on the span; strict order is only asserted on the finite pool.

The AP-cover client preserves the exact number of nonnegative real marks and distinct positive steps in three-term progression covers, by transporting them to natural numbers; the reverse is just the natural cast. This matches the input hypotheses of `Erdos650Three.f3_le_of_progression_cover` in Svyable/erdos-650 `research/f3-crt-counterexample/ProgressionTransport.lean` at f98dab41696e1ac9b5274615ee204f38df3ec90f. No donor license file was found, so the existing theorem is cited, not copied or rebuilt here; the new module certifies the profile transport independently, not the ensuing multiples-window bound. No absolute diameter, fixed-width transport, common-origin lattice, or first-failure assertion is made.

The exact irrational control checks floor(100√2)=141, approximation error <1/100, and positive 2−√2 while an arbitrary radix coefficient 19 reverses it. Independent exact integer-square control tested 625 comparisons of coordinate vectors in [-2,2]², and 169 three-term progression instances in the same pool with integer code 100a+141b; all agreed.

Lean 4.36.0, Mathlib fc4f59e577feb1a4956671bc04ac18aaaf8cd842. Focused warning-fatal source build, named standard-only axiom audit, independent kernel replay, plus ordinary repository verification.
