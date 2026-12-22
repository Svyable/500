# Exponent-set dichotomy: Palomar preflight

**Do not submit this branch.** It contains the proposed auditable endpoints and
metadata, not a Palomar-ready archive. The verified working development is at
[`41e22e5`](https://github.com/Svyable/500/tree/41e22e51837ef31d891e1e0923229416ee1e0116/novel/erdos16-escape/chen);
[exact-head CI](https://github.com/Svyable/500/actions/runs/50969104835/job/157349836198)
checked `Escape.exponentDichotomy`, `Escape.oscillation`, and the auxiliary
uniform thinning result with standard axioms and independent replay.

## Proposed submission

Lead with the arbitrary-exponent dichotomy. Chen's 2024 result for unrestricted
exponents is credited as prior work, not a novel claim. Include the downward
transition estimate as a second endpoint. The pure-Mathlib Challenge writes
out the density, representation, finite-union, and transition definitions. The
Solution is a definitional wrapper; it does not add hypotheses.

## Release blockers

1. The current proof and extracted donor build on Lean `v4.33.0`.
   [Palomar's current minimum](https://github.com/PalomarRegistry/PalomarSubmission/blob/main/toolchains.json)
   is `v4.35.0-rc2`. Port and replay the actual analytic dependency closure on an
   eligible Lean + Mathlib pair; a version bump in metadata is not a port.
2. The [pinned donor notice](https://github.com/plby/lean-proofs/blob/8822f7ddef30fadbd92e1c6ab4ed897af356af5e/src/latest/LICENSE)
   says *some* files are Apache-2.0, and does not identify the files used here.
   Confirm permission for the exact analytic sources and extracted proof
   fragments, or replace them with a clearly licensed derivation. No donor
   sources or generated excerpts have been vendored into this preflight.
3. Cut a standalone snapshot after those gates. Port all submitted Lean files
   to the module system, keep this Challenge's closure Mathlib-only, check the
   exact Lake manifest, and run warning-fatal build, Comparator and independent
   checkers at that snapshot. Authenticated registration is a separate action.

The branch CI, if passing, tests the endpoint wrappers against the pinned
**legacy** proof. It is not Palomar preflight acceptance or evidence of the
supported-toolchain port.
