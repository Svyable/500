# Erdős–Straus at the upper endpoint

The [Erdős–Straus conjecture](https://arxiv.org/abs/1107.1010) asks whether every integer n ≥ 2 admits a decomposition 4/n = 1/x + 1/y + 1/z in positive integers. We put a smallest denominator first and allow repetitions. `Straus.Conjecture` clears the denominators. The existence problem remains open here.

## Exact constant

For **every** solution with p prime and p ≡ 1 (mod 24), `Straus.sharp` proves

    p < 4x,    2x ≤ p,    (p+1−2x)² ≥ (22/23)(p+1).

The constant is optimal for this inequality over all such solutions. At p = 24793 the triple (12320, 12474, 3534490080) gives equality (`Straus.attained`). This concerns the largest possible first denominator across solutions. It does not bound the least search depth from below.

In fact `Straus.equality` classifies the inputs admitting equality throughout the residue class, even without primality. They are exactly p + 1 = 506u². The forward direction follows from 22 dividing the square of the gap, hence the gap itself. Conversely take x and y equal to 253u² ∓ 11u and z = p(23p+1)/4. There is no claim of infinitely many primes of this form.

## Proof

The equation forces x < p and p divides y or z. Exchange y and z so z = pw. If x ≤ 2p/5 the bound follows by squaring. Otherwise both y and z cannot be multiples of p. One would be at least 2p and the other at least p, forcing x ≤ 2p/5, or both would equal p and 2x = p.

Consequently p divides 4w−1. Write 4w−1 = kp, so k ≡ 3 (mod 4). The equation becomes

    4kxy = (kp+1)(x+y).

Thus x+y > p. If x+y ≥ p+2, use k ≥ 3 and substitute the lower bound for x+y into (12x−3p−1)(x+y) ≤ 12x². This gives 3(p+2−2x)² ≥ 5(p+2), which already forces (p+1−2x)² ≥ p+1 in this range.

At x+y = p+1 the identity is exact,

    k(y−x)² = (k−1)(p+1).

Modulo 3 this rules out k = 3, 15. Squares modulo 9 exclude 7 and squares modulo 16 exclude 11, 19. Hence k ≥ 23. This is where the constant enters.

## Pointwise obligation

`Straus.reduction` proves the original conjecture equivalent to the following assertion. For each prime p ≡ 1 (mod 24) there is an x in the sharp window above and a positive divisor t of (px)² with t ≤ px and

    t ≡ −px (mod 4x−p).

The factorization is classical. For background on divisor searches see [Bradford](https://arxiv.org/abs/1411.3403) and [the search-depth paper](https://arxiv.org/abs/2608.24035). No priority claim is made.

`Straus.pointwise` proves both directions at the same prime. Set d = 4x−p and order y ≤ z. Then (dy−px)(dz−px) = (px)². Conversely put y = (px+t)/d. Coprimality of d and t forces t to divide pxy, giving z = pxy/t. The other primes have direct formulas. Scaling by n/p lifts any prime divisor solution. The missing step is a divisor hit for **every** remaining prime.

Run `lake update`, `lake exe cache get Gap.lean`, then `lake env bash check.sh`. The test includes a deliberate strict inequality at the equality witness.
