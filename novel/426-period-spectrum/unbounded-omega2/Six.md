# Six-point tiles with a prescribed sequence of conflicts

Fix k. The **same** 2k distinct integer tiles have exactly 2ⁿ maximal
compatible subfamilies at fundamental period Pₙ for each 0 ≤ n ≤ k.
This describes a chain of periods. Other periods are left open.

Use Q₀ = 1, qⱼ = 6Qⱼ + 1, Qⱼ₊₁ = qⱼQⱼ and Pⱼ = 6Qⱼ.
For each j < k and a in {2,3}, take the six points

    Qₖ i + (Pₖ / qⱼ) [a divides i],     0 ≤ i < 6.

[Six.lean](Six.lean) adapts the size-14 proof in [Unbounded.lean](Unbounded.lean).
The two factors 2 and 3 suffice. In the collision argument the shifted
indices in the second tile are 0 and 3, and both 2 and i+1 avoid multiples
of 3 for those indices. In the other case 0 ≤ i−1 ≤ 4, so divisibility
by both 2 and 3 forces i−1 = 0.

## Why a pair becomes incompatible

The theorem `UnboundedSix.ladder` says a subfamily works at Pₙ exactly
when it takes at most one tile from each pair j < n.

* Taking both tiles forces forward translation by Pₖ/qⱼ. Since Pₙ divides
  Pₖ this is a period. For j < n, qⱼ divides Pₙ but fails to divide
  that translation, contradicting minimality.
* Choose aⱼ to agree with the selected tile in each of the first n pairs,
  filling empty slots arbitrarily. Use all integers x congruent modulo 6
  to the sum of aⱼ over j < n with qⱼ not dividing x. The existing mark
  argument gives least period Pₙ. For j ≥ n the shift preserves every
  summand, so both tiles work. For j < n only summand j can change,
  and the change is divisible by aⱼ, which suffices for unique decoding.

Thus maximality requires one tile per early pair and both per late pair.
For k = 2 the periods 6, 42, 1806 give respectively 1, 2, 4 maximal families.
Run `bash check.sh` for Lean compilation, replay, axiom checks and the
independent finite check of these three examples.
