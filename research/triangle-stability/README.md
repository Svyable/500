# Triangle stability: exact discriminant certificate

Inspired by Jouni Helminen, *Cycle Traces and Hyperbolicity on Products of Curves*, Hexagon 2612.10132v1, Theorem 6.1. https://hexagonmath.org/pdf/2612.10132v1. Classical triangle specialization; no donor code copied.

For positive edge energies A,B,C, the polynomial xyz - Az - By - Cx + δ is nonzero whenever Im x, Im y, Im z are positive iff δ² ≤ 4ABC. A direct algebraic proof uses the signed cross product after isolating y, avoiding a general stability-to-Rayleigh theorem or spectral representation. Beyond the interval, choose x=i, z=t+iε, t=δ/(2A) and explicit positive ε depending on the excess discriminant, and solve for y. Its imaginary part is then positive.

The exact limiting shifts -2, 0, 2 at unit energies all satisfy stability, while 3 does not. Thus even proving stability does not identify the synthetic arithmetic cycle constant. This draft does not derive that constant, arithmetic cohomology, the general cycle theorem, or a new priority claim.

Verification gate: pinned Lean and Mathlib, warning-fatal build, named standard-only audits, fresh module replay. Until the exact hosted receipt passes, the file is a proof candidate.
