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

## Independent statement package (mechanical preflight only)

This directory is a standalone Lake project. Its receipt before the statement
wrappers was [54d0854 / run 51607213607](https://github.com/Svyable/500/actions/runs/51607213607/job/159510235638):
7,736 build jobs, 21 module replays, 37 standard-only declaration audits.

- `Challenge.lean` defines the set of avoided odd integers, sparse sets, rays,
  approximation, and downward transitions independently using only Mathlib.
  Its two theorem placeholders are intentional comparator challenge statements.
- `Solution.lean` repeats those definitions and proves both exact statements by
  the certified `Escape.exponentDichotomy` and `Escape.oscillationLinear`.
  No additional hypotheses are introduced. For even d the transitions are between
  odd integers and are nontrivial; odd d makes the second condition automatic.
- `comparator-erdos16-linear.json` selects both endpoints and only the three standard axioms.
- `formalization.yaml` records mathematical and formalization credit. Chen's
  2010 linear unrestricted supply and 2023 unrestricted classification are
  prior results. Romanoff's moment method and Ford's explanation are background.
  The arbitrary-exponent and directed-transition formulations are the scope of
  this package, not claims of historical priority.
- Run `bash verify-comparator.sh` from this directory for an independent
  statement comparison, standard-axiom checks, and a mandatory negative
  control changing the dichotomy to the false negation. The official pinned
  Palomar reusable workflow is additionally run as a mechanical preflight.
  Neither CI path submits or registers the work.

This package is under Apache-2.0. The vendored `THIRD_PARTY.md` contains the
original donor's own mathematical and library credits; it describes its donor
repository, not an authorship claim for this adaptation. The actual donor is
haoruilee/jsp-000704-lean at the immutable pin above. The package no longer
depends on the old plby proof library with ambiguous distribution permissions.

## Root-only immutable submission snapshot

The parent source is the nested research package at 1b482c75f9330d936e636e2d2832daf5a5308774. Palomar's
mechanical verifier checks module headers repository-wide, so this dedicated
branch intentionally contains only the standalone package. It must **never be
merged into main**. Its tracked source modules are byte-identical to the nested
research package. Only standalone workflow paths and this note differ. CI is a
preflight, not registration.

The unique Comparator path distinguishes this result from the already registered trifference package at the root `comparator.json` identity.

### Credit update
The exact Apache-2.0 donor pin ea1ba3311843322db540d2aba40043a5561d8115 is registered for the distinct Erdős #851 theorem as [PALOMAR-2026-12-24-000114, version 1](https://palomar-registry.org/entry?id=PALOMAR-2026-12-24-000114&version=1). For even d the linear eta dependence is order-sharp as a written observation: let A contain only the counted exponents, and take eta=|A|/floor(log2 X). Each counted exit has a prime-plus-power representation, so there are at most |A| π(2X+d)=O(eta X) exits. This elementary upper observation is not a third Comparator endpoint.
