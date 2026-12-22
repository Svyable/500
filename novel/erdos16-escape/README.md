# Erdős 16 via one missing residue

See [the exponent-set dichotomy](chen/README.md) for the full perturbation theorem, the extension, and its separate replay.

Let U consist of odd natural numbers with no representation as a prime plus
2^k, including k = 0. All progressions below start at a natural number
and have positive step. Their indices start at zero.

* `Escape.escape` constructs a whole progression in U at −1 modulo any
  prescribed positive integer d.
* `Escape.uniformEscape` constructs one progression in U disjoint from
  **every** progression contained in U whose step divides d. The starts
  can be arbitrarily large.
* `Escape.finiteRefutation` takes the product of the proposed steps.
  The missed progression cannot fit in a set of asymptotic density zero.
  The finite family may even be empty.
* `Escape.erdos16` specializes this to the single progression in
  [Formal Conjectures](https://github.com/google-deepmind/formal-conjectures/blob/d4399c9755950c03b62b547218037120d8d73865/FormalConjectures/ErdosProblems/16.lean).
  The definitions here are local. No FC theorem is imported.

## Why −1 works

Put X_i = 2^(2^i). Choose a positive i maximizing gcd(d, X_i³ − 1).
Squaring preserves every divisor already in this gcd. Hence for j ≥ i
no odd prime of X_j³ + 1 divides d. Otherwise the next gcd would grow,
since that prime cannot also divide X_j³ − 1.

**A represented number.** In particular X_i + 1 is coprime to d.
Dirichlet gives arbitrarily large primes congruent to −1 − X_i modulo d.
Adding X_i puts a represented number past any proposed start in the
class −1. This rules out every progression through that class with
step dividing d.

**An exceptional progression.** Put L = i + 3. For j = i, i+1, i+2 take
a prime divisor of X_j² − X_j + 1. These divide X_j³ + 1 and are
distinct by squaring. Modulo each, X_j has sixth power one and square
different from one (the factor is odd and not divisible by 3).
Thus X_L has order three modulo each and all three primes are coprime
to d(X_L − 1). Prescribe n congruent to 1, X_L, X_L² respectively.
This covers exponents divisible by 2^L, by reducing the quotient modulo
three. Also prescribe n congruent to −1 modulo d(X_L − 1). For any
remaining exponent k write k = 2^j times an odd number, j < L.
Then X_j + 1 divides both X_L − 1 and 2^k + 1.

In a representation n = 2^k + p, one of these divisors must equal p.
Bound them by B = X_L plus the three primes. Multiply the modulus
d(X_L − 1) by 2^(B+2) before applying CRT. For k ≤ B+1 the positive
integer 2^k + p + 1 is too small to be divisible by that power.
For larger k the same holds for p + 1. This removes even the sparse
exceptions. The construction alone uses no prime distribution theorem.

## Attribution and scope

This is a Lean proof of known mathematics. See Yong-Gao Chen,
[A conjecture of Erdős on p + 2^k](https://arxiv.org/abs/2312.04120),
especially §2, Corollary 1.2 and the power-of-two refinement in §5.
The [perturbation and classification project](chen/README.md) proves
Chen's full Theorem 1.1 and classifies arbitrary restrictions of the exponent set. FC credits
[Chin using Aristotle](https://github.com/danielchin/proofs/blob/main/Proofs/ErdosProblems/Erdos16.lean)
for the one-progression theorem and
[Horodnyk](https://github.com/anatoliiohorodnyk/lean-fc-proofs/blob/5da9642575b26c2c816a49bcb56b33fed5456619/Proofs/T_Erdos16_erdos_16_variant_erdos.lean)
for existence of an exceptional progression. No priority claim.

## Replay

From this directory with elan installed, run
`lake exe cache get` then `lake env bash check.sh`.
The script compiles both modules with warnings fatal and checks the
three final axiom reports. It also duplicates residue 1 in place of
residue 2 and checks the resulting type mismatch.
Both modules are replayed with leanchecker.
