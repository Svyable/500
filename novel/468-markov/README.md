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

## Coupling both companions

For arbitrary odd primes p,r and positive exponents n,k write

    3m − 2 = pⁿ f,    3m + 2 = rᵏ g,    L = lcm(f,g).

`Markov.collision_bound` proves that distinct sorted triples with maximum m
force **m ≤ 8L⁴**. Hence `Markov.unique_coupled` proves uniqueness for
**8L⁴ < m**. The strict inequality matters. Both statements use the original
positive Markov equation. No height estimates or finite verification ranges
are assumed.

### Why the signs can be coupled

Assume a < c after exchanging triples. Equal first entries were handled in
`sameLeft`. The Markov equations give 2ab,2cd ≤ m here. Indeed ab ≤ m
first, and a²+b² ≤ 1+(ab)² ≤ 1+mab, so 2mab ≤ m²+1.

Modulo each odd prime power the corresponding squares agree. Each power
divides a difference or a sum, since a common prime divisor of both would
divide m and then 2. Clear both denominators with L. Write X for the chosen
combination of b−a and d−c and Y for that of b+a and d+c.

| Signs on the second triple in X,Y | z | t |
| --- | --- | --- |
| −,− | −d | a−c |
| −,+ | c | a+d |
| +,− | −c | a−d |
| +,+ | d | a+c |

In every row X=b+z−t and Y=b+z+t. Put Z=|z| and let W be the other
coordinate of the second triple. There are integers J,K with
LX=(3m−2)J and LY=(3m+2)K. Subtract to get

    (3m+2)(K−J) = 2Lt − 4J.

Since −L < 2J and J < L, equality K=J would force −1 < t < 2.
All four rows exclude that. Using |t| ≤ 2W−1 and W ≥ 2 gives
3m+2 < 5LW, so 2WZ ≤ m forces Z < L. The same identity gives |K−J| < L.

Adding instead gives 2Lb ≡ 2(K−J)−2Lz modulo m. Therefore m divides

    (2La)² + (2(K−J)−2Lz)².

This positive integer is at most 8L⁴ because a ≤ Z < L. The same two
numerators occur in both steps.

### Checks and limitations

* `instanceCoupled` proves the pair at 48928105 is (433,37666), including
  kernel-checked primality. Run `bash check.sh` for all three modules.
* `coverage_limit` checks (1,10946,28657) and proves no eligible choice of
  powers passes this size test. This is a limitation of the criterion.
  It gives no pair of distinct triples.
* `python3 example.py` separately checks the arithmetic at 36332699889481
  with cofactors 17 and 65. This larger illustration uses Python trial
  division and is outside the Lean audit.

The unrestricted problem still requires excluding collisions in the region
m ≤ 8L⁴ for every available choice, including maxima without an eligible
pair of odd prime powers. Compare the individual companion power bounds
linked above. No claim of mathematical priority is made.
