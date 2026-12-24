# Licensed analytic replacement for the #16 η-linear proof

This isolated slice is based on Claude's exact #470 head 95508fe9e9b162394536cbb167a2fe36cf6b8a01.
Do not merge it into that moving branch or claim the complete port yet.

- Mathlib 4.36 pin fc4f59e577feb1a4956671bc04ac18aaaf8cd842 provides fixed-modulus PNT
  `Nat.tendsto_card_prime_modEq_mul_log_div_atTop`, eliminating the old #387 PNT donor.
- Apache-2.0 donor haoruilee/jsp-000704-lean exact pin ea1ba3311843322db540d2aba40043a5561d8115
  supplies Mertens, Romanoff and BrunSieve. Their headers and THIRD_PARTY notices are retained.
  Sifted.lean extracts CRT counting and the one-/two-shift lemmas from Main.lean, exposing the
  two-shift upper bound without changing its proof.
- LicensedRow.lean uses the exact Romanoff uniform tail to bound every fixed exponent row,
  gives a finite row-cost lemma, and pins the Mathlib PNT signature.

The full candidate assembly is now present:
- LicensedSupply uses weighted Mathlib PNT directly at X and X+floor(X/2), hence avoids the old #387 donor.
- LicensedCost uses the one-dimensional upper sieve on the diagonal and the two-dimensional upper sieve off-diagonal; the row's singular-factor sum is uniformly bounded.
- LicensedCutoff sets J=floor(log₂ X), t=32(b+2), z=2^(J/t), with fixed W,b, and proves the requisite JV=O(1) and J² remainder≤X.
- LicensedEnergy performs exact finite incidence double-counting and combines these modules into the original RowEnergy and Energy interfaces.
- The original #470 pure modules are ported at this Mathlib revision. Analytic imports only the licensed replacement; the original #470 branch is untouched.

The final gate is the dedicated exact-head CI's warning-fatal compilation, kernel replay of each module, and standard-axiom checks on the original exponentDichotomy, uniformThinningLinear and oscillationLinear statements. No priority claim; no publication or Palomar submission from this branch.
