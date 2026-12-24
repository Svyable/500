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

Remaining: bound diagonal by the ordinary PNT, choose fixed W and b, z=floor(X^(1/t)) with t large;
Mertens II gives J V=O(1) and J² rem=O(X), J=floor(log₂X). Compose into the exact
Escape.RowEnergy and derive Energy by summing rows. Derive Escape.Supply directly from
fixed-modulus PNT at x and 4x/3 inside (x,x+floor(x/2)]. Port existing pure local #470
modules with module headers; then Compare exact dichotomy and linear endpoints.
All dependencies above are licensed, but this first stage is NOT a certified replacement
of #470 until the build and final statement audit pass. No priority claim.
