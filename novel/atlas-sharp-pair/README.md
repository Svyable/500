# Two finite sharp results and a two-coset obstruction

The numbers are ProofAtlas importance ranks on 20 December 2026.
None of the three general problems is marked resolved.

## Random-order online matching (493)

Fix n offline vertices and n online arrivals, with a perfect matching promised.
Each arrival reveals its neighborhood. Matching decisions are irrevocable.
The adversary fixes the graph before the uniform arrival permutation. The
randomized algorithm maximizes its worst-case expected matched fraction.

| n | graph orbits | retained splits | optimum | hard prior on row masks |
|---|---:|---:|---:|---|
| 3 | 15 | 2 | 5/6 | (1,3,7) |
| 4 | 149 | 99 | 2837/3456 | (1,3,5,15) with probability 1/3 and (1,3,6,15) with probability 2/3 |

The hard priors also uniformly randomize column labels. A mask has bit i
set exactly when offline vertex i is adjacent. No claim about an improved
unrestricted competitive ratio follows from comparison with these small games.

### Reduction and trust boundary

1. Greediness suffices. Simulate the original policy. When it skips or
   requests an already occupied vertex, take any free neighbor if possible.
   The actual matched set contains the simulated one after every arrival.
2. A uniform initial permutation of the offline labels cannot decrease the
   worst-case guarantee. For the converse, the adversary can randomize
   labels. Online names, if supplied, can likewise be independently shuffled.
3. Encode each column by its entire observed incidence bit string and its
   occupied flag. The first row is nonempty, so the greatest string length
   recovers the depth. Conditional on an observed prefix, unoccupied columns
   with identical histories are exchangeable under the random permutation.
   Use a fixed representative within a class. The sorted column records
   and previous nonforced choices describe the decision up to relabeling.
   In particular a column that is still free was free at every earlier step.
   The identity of an occupied vertex within its earlier class adds no
   information about future free vertices. One must average over all column
   permutations even when enumerating graphs only up to isomorphism.
4. Each plan entry is a realization weight. At a decision the outgoing
   weights sum to the parent. Divide by the parent to recover a policy,
   choosing arbitrarily at zero mass. Forced actions preserve weight.
   The payoff coefficients sum terminal matching sizes over both permutations,
   counting repeated masks with multiplicity. Subtracting a common coefficient
   from siblings and transferring it to their parent preserves every payoff.
   A discarded split can be completed arbitrarily. Every retained parent
   is rooted, as checked by the generation and audit steps.
5. The lower certificate is an integer realization plan. The upper theorem
   handles all common-denominator rational plans, with arbitrary positive
   denominator. Real randomized policies give the same supremum by density
   of rational choices in each finite simplex and continuity of each of
   finitely many payoffs. Equivalently the upper prior can be evaluated
   by backward maximization over deterministic choices.

Matching.lean proves the two finite systems of inequalities in both directions.
The identification with online play above is a mathematical argument outside
Lean. Run python3 audit.py to reconstruct all graph orbits, labeled histories,
and inequalities, check the witness, and independently maximize against the
hard prior before dropping any splits. The checker uses integers and fractions
and needs no optimization package. The original LP was used only for discovery.

## Five-cycle blowups (488)

Take five nonempty independent parts and complete joins precisely along
the cycle. Every two edges conflict under strong edge coloring, so the
strong chromatic index equals the number of edges. Write d for maximum
degree, r for its parity, and T(s) = 5d² − 2ds + s². For d ≥ 5 the two
largest distinct values are T(r)/4 and T(r+2)/4. Their gap is d−r−1.

For part sizes aᵢ, put uᵢ = d−aᵢ₋₁−aᵢ₊₁ and s = Σuᵢ. Expansion gives

    4E = T(s) − 4 Σ uᵢ uᵢ₊₂.

The sum s has parity r. At s = r all products vanish. Otherwise s ≥ r+2.
Through s = d use monotonicity of T. Above d the degree sum gives E ≤ d².
Both levels are attained with sizes (a,a,c,c,a), where 2a = d−s and c = a+s.
CycleGap.sharp includes the witnesses and the gap, with fourfold scaling.
The translation from blowup sizes to graph invariants is outside Lean.

Chung, Gyárfás, Tuza and Trotter proved the classical maximum and uniqueness
for the larger class of 2K₂-free graphs in [The maximum number of edges in
a 2K₂-free graph of bounded degree](https://fanchung.ucsd.edu/mypaps/fanpap/106maxedges.pdf).
Only the second level within positive cycle blowups is a candidate addition.

## Planar abelian difference sets (481)

Let D have order n, so |D| = n+1 and every nonzero group element occurs
exactly once as an ordered difference. Put v = n²+n+1. For **any two cosets
of proper subgroups** let k count the points of D in their union. Then

    7(k−1)² + 7 ≤ 6v.

Indeed every prime divisor of v except 3 is 1 mod 3 by the order of n
modulo that prime. Also 9 never divides v. Thus there is at most one
subgroup of index 3 (two distinct ones would give a quotient of order 9).
For distinct subgroups H,K one index is at least 3 and the other at least
7. Since |H ∩ K| ≥ |H||K|/v, their union has size at most 3v/7.
The same bound holds for equal subgroups. Partition the covered points
between the two cosets, assigning overlaps once. All a(a−1)+b(b−1)
internal ordered differences are distinct in (H ∪ K) minus zero.
Use (a−b)² ≥ 0 to obtain the displayed inequality.

For n ≥ 6 this rules out k = n+1 since n²−6n+1 > 0. For n = 5 the group
has prime order 31. The cutoff 5 is sharp. In Z/21 the set {3,6,12,7,14}
has order four and lies in the union of multiples of 3 and multiples of 7.

**Consequence.** Scalar multipliers preserving D are Sidon modulo the
group exponent for n ≥ 5. Indeed a+b = c+d modulo the exponent implies
ax+bx = cx+dx for every x in D. Uniqueness of nonzero differences forces
ax = cx or ax = dx. The two kernels cannot cover D unless one is the
whole group. For multipliers preserving D up to translation, first center
D by subtracting its mean, possible since gcd(n+1,v)=1. Then the translations
vanish by summing. At order four the example really has 8+16 = 1+2 mod 21
among distinct stabilizing multipliers. The same kernel argument works
for additive endomorphisms preserving D.

TwoCosets.lean checks the numerical capacity implication and order-four
witness. The subgroup count remains on paper. [Multiplier rigidity](Multiplier.md) now proves the Sidon conclusion independently in Lean and gives two numerical exclusions. This does
not preclude all non-prime-power orders. Compare Gordon's Theorem 1.1
in *Some restrictions on orders of abelian planar difference sets*,
which gives an lcm divisibility test. No priority claim is made for the
corollary or for either finite matching value.
