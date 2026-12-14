# Sharp simultaneous resilience for prime gaps 2 and 4 (Atlas 391)

**Exact target.** For a finite admissible set U of k natural numbers let
tau_g be the minimum number of deletions needed to hit every pair
{x,x+g} contained in U. Then the maximum, over all admissible k-sets, of
min(tau_2,tau_4) is floor(2k/5), with one set attaining the bound for both
gaps. This does not prove infinitely many actual twin or cousin primes.

The written result was isolated in #58 (c89bcaf); the present branch
implements the complete finite-set proof with a different upper mechanism.
Admissible uses the exact missing-prime-residue predicate of the
#56 PrimePatterns work. No external proof code is copied. Historical
priority has not been established.

**Upper mechanism: periodic capacity routing.** Choose one omitted residue
modulo each of 2, 3, and 5 and translate simultaneously so the omitted
residues become zero. Allowed residues modulo 30 are 1,7,11,13,17,19,23,29.
There are three directed residue edges of gap two (11→13,17→19,29→1)
and three of gap four (7→11,13→17,19→23). Route three charges per gap-two
edge and two per gap-four edge to the two capacity slots at its endpoints.
The full residue/tag table is injective (15 of 16 slots used). Lifting
that table gives an actual injection for every finite U, regardless of
magnitude or gaps between components. Thus 3e2+2e4<=2k.
Admissibility modulo 3 prohibits two same-gap edges meeting, so every
deletion set must have at least e_g elements, and the set of all left
endpoints attains exactly e_g.

**Attainment.** Map i<k to M*floor(i/5)+b(i mod 5) where
M=30*k! and b=[0,2,6,8,12]. Distinct offsets are separated by blocks.
For every prime p<=k, the spacing is divisible by p and the base block
omits a residue; for p>k, cardinality alone ensures admissibility.
For each j<floor(2k/5), index 5*floor(j/2)+2*(j mod 2) supplies one
gap-two edge; adding 1 supplies a gap-four edge. Both next indices lie
below k. The upper bound forces equality. All sizes, including 0, are covered.

**Certification.** GapResilience.lean is a full proof-source candidate;
six printed endpoints, forbidden-proof-token gate and warnings fatal
on pinned Lean 4.36.0/Mathlib fc4f59e. Local Lean unavailable. Do not
claim kernel certification until the dedicated exact-head workflow
passes. Independent Python controls check the routing, arbitrary
prefix lengths through 300 and every subset of two wheel periods.
Dropping mod-5 admissibility is falsified by {0,2,6,8,12,14}.
No upstream/Palomar submission or resolution of the parent prime conjecture.

## Exact unequal deletion costs

[Region.lean](Region.lean) classifies the entire joint range. A single
admissible k-set has minimum deletion costs a for gap 2 and b for gap 4
if and only if

    2a ≤ k,   2b ≤ k,   3a + 2b ≤ 2k.

The deletion sets for the two gaps can differ. The individual caps come
from disjoint edges of the same length. The earlier weighted inequality
gives the remaining facet. The diagonal recovers the earlier floor(2k/5).

For sufficiency concatenate blocks with (size,a,b) equal to (5,2,2),
(4,2,1), (6,2,3), (4,1,2), (3,1,1), (2,1,0), (2,0,1) or (1,0,0).
The asymmetric corner (6,2,3) needs the second pattern at offsets
86,90,92,96,98,102. Its union with the first pattern 0,2,6,8,12 misses
a residue at every prime. Translate each appended block by a sufficiently
large multiple of the final k factorial. This preserves the missing
residues at all primes through k and prevents any new cross-block edges.
Larger primes are automatic by cardinality.
