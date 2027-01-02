# Parity refinement (independently kernel-replayed)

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

## Exact verification receipt

The corrected semantic revision [e6d4560e](https://github.com/Svyable/500/commit/e6d4560e2df72976b9936a5125e964ff06b35bb3)
contains the exact verified `Residue/Parity.lean` blob
`4d5b8bbcbfce7626fa618b1242d114369ed27e33` and checker blob
`d56af3cfbe48299cc119cfd9e6389cb6e612bdfe`. The
[focused exact verification](https://github.com/Svyable/500/actions/runs/53277353771/job/164991835935)
at verifier revision `d493a2625bcfb74ee60c01f956d8c593f8c6f490` passed
1,977 native build jobs, direct warning-fatal compilation of both
modules, 40 exact named standard-only audits (15 donor and 25 parity),
and independent fresh replay of both `Residue` and `Residue.Parity`.
The finite checker passed in both normal and no-JIT modes. The previous
failed attempt is superseded, not counted as verification.
Ordinary integration CI is separate from this historical focused receipt.

The native project retains Lean 4.36.0 and Mathlib
`fc4f59e577feb1a4956671bc04ac18aaaf8cd842`. To reproduce, use the
ordinary repository workflow's exact source and dependency checks,
`lake build Residue.Parity`, strict direct compilation of both files,
all 40 named axiom audits, fresh replay of both modules, and
`node check-parity.mjs` plus `node --jitless check-parity.mjs`.

This is not a proof of the original asymptotic Erdős problem 1143.
At the time of this historical receipt, the stronger equality characterization had not been formalized. See the later independently replayed [rigidity refinement](Rigidity.md).
