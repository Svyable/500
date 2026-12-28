# Finite shift quotient

Native Lean 4.36 source for the ordinary finite integer approximant of OpenAI, *Synthetic arithmetic cohomology II: Comparison to Galois cohomology* (25 December 2026), [lines 5253–5277](https://github.com/openai/math/blob/main/preprints/Synthetic-arithmetic-cohomology-II-Comparison-to-Galois-cohomology-December-25-2026/build/main.tex#L5253-L5277). This is a classical finite arithmetic adapter, not a new mathematical result or a formal proof of any synthetic rank-completion claim.

We transpose the paper's upper-shift orientation: column i imposes e_(i+1)=a e_i for i<n−1, and the last imposes a e_(n−1)=0. The modular observation is the power-weighted sum modulo a^n. The recursive proof peels off each last equation and yields an integer preimage precisely when that residue vanishes. Native matrix multiplication implements the recursion; the actual additive cokernel is identified with ZMod(a^n). The determinant is a^n. For n=0 the modulus is one; for a=0 and positive n the quotient is infinite (ZMod 0), with Nat.card zero, rather than a finite positive order.

The equal-residue and scaled-signal criteria permit later composition with modular observation budgets without inventing another carrier. No code is copied from the cited source; credit OpenAI for the motivating finite approximant.

Verification: run `lake update`, `lake exe cache get`, `lake --wfail build`, then `lake env lean -DwarningAsError=true FiniteShiftQuotient.lean` and `lake env leanchecker -v FiniteShiftQuotient`. The source audits all 24 public declarations. The exact-head workflow is the verification record; do not infer verified status from source alone.
