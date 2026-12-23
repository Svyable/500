# End-to-end prime-power capacity optimizer for Erdős #278

This sequel to #403 supplies the multi-coordinate and actual integer CRT
assembly missing from #319. The exact theorem is
`Erdos278.CapacityCRT.integer_capacity_optimizer`.

Specify a finite set of coordinates, positive pairwise coprime bases p_k,
maximum exponents E_k, and active events at each coordinate. Give each active
event its rank in a nondecreasing exponent list e_k with e_k≤E_k; ranks are
injective and lie below the prescribed length n_k. The integer modulus of an
event is the product of its active prime powers. (The rank data are explicit
inputs, rather than an unformalized choice of a global common sort order.)
If each coordinate's integer Kraft budget satisfies

    sum_(j<n_k) p_k^E_k / p_k^e_k(j) ≤ p_k^E_k,

then there is one actual integer residue assignment attaining the maximum
covered number of residues modulo L = product_k p_k^E_k, against every other
assignment of residues of the same moduli. Empty events and moduli 1 are
allowed. Primes need not be supplied as actual primes; positive coprime bases
are enough. Repetitions of moduli are permitted as separate events.

## Book spine

1. Each local Kraft budget buys disjoint cylinders (#403).
2. Freeze all but one coordinate. All surviving events share a local union.
   Disjoint local classes achieve the sum of class sizes for every eligible
   subset, except if a free event already covers the full fibre. This is
   simultaneous dominance, not separate optimization of each fibre.
3. Replace the coordinates one by one. No step loses coverage. A single
   joint profile therefore maximizes the entire product count.
4. CRT is a proved bijection of finite periods, and equality modulo a
   pairwise-coprime product is equivalent to equality in every factor.
   The local choices transport to actual integer residue choices, not just
   independent formal variables. The score is explicitly the cardinality
   of the covered period set.

## Scope and checks

The original Erdős #278 asks for the maximum for arbitrary moduli. This
theorem handles the stated capacity class, not unrestricted #278. It is a
formalization of the written criterion in #319 using classical Kraft and
CRT and the coprime-disjoint optimizer in [Schroeder's Theorem A](https://michaelschroeder.ai/research/Erdos278/companion).
No historical novelty claim. The independence-polynomial closed-form
evaluation is still a written consequence, not a Lean endpoint here.

Eleven new named standard-axiom declarations compiled warning-fatally and
independently replayed in Lean 4.36.0 / Mathlib fc4f59e. The independent
Python verifier enumerated 1,414 eligible capacity instances and 6,370,026
competing residue assignments, comparing the optimizer, full CRT period,
and written independence-polynomial formula, both normally and with -O.
AI-assisted.
