# Markov uniqueness with a large prime power in 3m − 2

[ProofAtlas v36, December 17, rank 468](https://www.proofatlas.ai/data/open-problems/top500-v36-status-6-neon-1.json).
The full conjecture asks whether a common maximum determines a positive Markov
triple up to permutation. This directory proves a subcase. No priority claim.

Take any two triples with 0 < a ≤ b ≤ m and 0 < c ≤ d ≤ m satisfying
a² + b² + m² = 3mab and c² + d² + m² = 3mcd. Write Q = 3m − 2.
For any odd prime p and positive n with P = pⁿ dividing Q,

* `Markov.unique` proves (a,b) = (c,d) if Q ≤ 5P.
* `Markov.unique_scaled` also permits 4Q ≤ 15 min(a,c) P.
* `instanceFive` checks the boundary Q = 5 × 8269589 at m = 13782649.
  The pair is (34,135137). The proof supplies the triple and checks primality
  by kernel reduction of trial division through 2876.

## Argument

The prime hypothesis excludes m = 1,2. Equal first entries force equal
second entries since otherwise b+d = 3ma > 2m. Order the competitors by a < c.
Write x = b−a, y = d−c. Then x² + m² = Q a(a+x), and likewise for y.
First 5x < 2m by comparing Q(1+x) with x²+m² on [2m/5,m].
Indeed 25 times their difference is
(5x−2m)(13m−5x) + m² + 25Q − 50x, strictly positive there.
Squaring the bound and using a² ≥ 1 gives 5ax + 2 < 2m.
Apply this twice. Since c ≥ 2, we get 5(x+y) < Q.
Also 15a(x+y) < 4Q. Either hypothesis gives x+y < P.

Yet P divides (x−y)(x+y). Its prime cannot divide both factors, since
that would force p to divide x, then m, then 2. Thus x = y. The norm
identity gives a(a+x) = c(c+x), impossible for a < c.
The remaining case requires ruling out collisions for which every such P
fails both size tests.

## Provenance and replay

See [Baragar](https://doi.org/10.4153/CMB-1996-001-x) and
[Zhang, Theorem 2](https://arxiv.org/abs/math/0612620) for prior companion
tests, including Zhang's factors 1, 4 and 8. See also the
[written power bounds](https://itsdavis.com/solved-conjectures/results/markov-uniqueness/power-bounds/)
for related sum and difference arguments. This proof uses only Lean 4.36.0 Std.

Run `bash check.sh` with the pinned toolchain. The script builds into a fresh
directory, audits the expanded statement and transitive axioms, replays both
modules with leanchecker and requires rejection of a wrong coordinate.
