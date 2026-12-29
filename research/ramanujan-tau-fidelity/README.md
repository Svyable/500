# Held native Ramanujan tau definition fidelity

Not a native proof of the Ramanujan–Petersson bound. No donor modules imported.
The gln recon found an existing complex analytic coefficient theorem outside its
MIT compared target list: GeneralLinearForms.Examples₂.examples.2.2.1.deligne,
source `AutomorphicForms/GeneralLinear/NumberFields/AutomorphicForms/Examples/EllipticTheorem.lean`
at 2e2c0bfdd88ec0fd0bc137d3b503558aeb2d7474 (blob 85e488748b8dcbf2a396feee5ea9b6a339dee2dd).
Its type uses the analytic q-expansion; FC uses integer formal Euler-product
coefficients. This candidate makes the semantic comparison explicit.

This revision attempts to discharge the analytic convergence gate by restricting
to compact sets in the open unit disk and using convergence of continuous maps.
Once the native build and replay pass, the coefficient identity is unconditional.
A separate analytic divisor bound would still be required to prove the exact existing
FC solved statement. No donor bound is assumed or imported. Raw tau(2) is not a normalized Satake
trace; both raw q¹ coefficients equal one.

Pinned FC 81b9ece3370fcb843744d41c74fa69ae8a125ac4 (RamanujanTau.lean blob
42e9bdb6a8cba7195f8b66f1265cc716df397449), Mathlib fc4f59e577feb1a4956671bc04ac18aaaf8cd842.
No mathematical novelty, official Comparator, or global proof closure claim.
