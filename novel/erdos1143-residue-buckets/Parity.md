# Parity refinement (source candidate, not yet kernel-verified)

This additive leaf imports the previously verified `Residue` module,
without changing its source, tests, or historical verification receipt.

Each of the three residue buckets modulo 3 is split by parity. For each
unordered residue pair, count the same-parity and opposite-parity pairs.
The three consecutive multiples selected for each odd prime produce one
same-parity edge (distance 2p) and two opposite-parity edges (distance p).
Orient by residue so each edge has a canonical pair representation.
Each same-parity edge determines its prime by the distance, and each
opposite-parity edge determines its prime by the distance and which
consecutive pair by the sum of its endpoints.

Consequently the number m of primes is at most the same-parity capacity,
and 2m at most the opposite-parity capacity. The previous square bound
still applies. For primes 5 and 7 in (0,21], the square bound on m is 5
and the opposite-parity bound is 4. A single prime 5 in (0,15] attains
both parity capacities. Exact finite JavaScript controls independently
enumerate 24,528 blocks with 23,983 strict refinements and 281 both-capacity
equalities. These are regression controls, not a proof.

The source is written but not compiled. The proposed entry point is
`lake build Residue.Parity`, followed by warning-fatal direct compilation,
named standard-only axiom audits, independent fresh replay of
`Residue.Parity`, and `node check-parity.mjs`. The existing native project
pinned to Mathlib v4.36.0 supplies the dependencies.

This is not a proof of the original asymptotic Erdős problem 1143.
The stronger equality-characterization argument has not been formalized.
