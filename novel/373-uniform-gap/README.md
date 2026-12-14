# Erdős 373 · uniform gap

The target in `Gap.lean` is `Gap373.gap`. For naturals n, a and an arbitrary
list l with every entry at most a, if n! = a! ∏ (x! for x in l) and
1,000,000 ≤ n < 2^127, then n − a ≤ 6. This allows repetitions and even
0! and 1!. The proof does not use abc.

The restriction a < n − 1 in the Formal Conjectures problem then leaves gaps
2 through 6. The theorem alone does not classify those cases or settle the
range below one million.

## Argument

Write v(x) for the exponent of 2 in x!, V for the sum of v over l and P
for the product of its factorials. Halving gives v(x) = ⌊x/2⌋ + v(⌊x/2⌋).
Thus x − b ≤ v(x) ≤ x for x < 2^b. With d = n − a ≥ 7 and a < 2^b,
cancellation and valuation additivity give

    a^d ≤ P,     V ≤ d+b.

A bound x! ≤ B^v(x) for every tail entry now gives P ≤ B^(d+b).
The proof chooses B so that this is strictly smaller than a^d.

* For d ≤ 127, choose b by the bit length of a. The five exact tables
  check B = 24, 32, 40, 64, 128. The cost bound first limits x via
  ⌊x/2⌋ ≤ v(x), then sharpens this using the nine-bit estimate.
* For 128 ≤ d ≤ 511 use B = 512. For 512 ≤ d < 65536 use B = 50000
  and compare fifth powers. The bounds follow by pairing opposite factors
  in x! and absorbing the bit-length loss into a power of 2.
* For d ≥ 65536 use B = ⌊3a/4⌋. Cubing gives 2B³ ≤ a³ and the
  available 2^d exceeds the entire loss B^(3·127).

The large-gap estimate needs a ≥ 200000. Otherwise the same product
bound applied to **all** entries would give n! ≤ 150000^n, contradicting
(n+1)^n ≤ 4^n n! for n ≥ 1000000. The latter follows by induction at ⌊n/2⌋.

## Replay

With the pinned toolchain and mathlib dependency, run
`lake update`, `lake exe cache get` and `lake env lean Gap.lean`.
The file prints the axioms of the final theorem. The finite tables use
`decide +kernel`.
