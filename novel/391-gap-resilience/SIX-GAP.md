# Six-gap resilience: sharp one-third density

A complete finite extremal theorem, extending the two-gap results in #68/#124.
No conjecture about actual prime occurrences is assumed or proved.

For a finite admissible set U of natural numbers, let d_g(U) be the
minimum number of points whose deletion destroys every pair of difference g.
The Lean endpoint SixGapResilience.sharp_six proves:

* For every U, some g in {2,4,6,8,10,12} has d_g(U) <= floor(|U|/3).
* For every m >= 0, an admissible set of size 9m has d_g(U) >= 3m for
  every one of the six gaps. Therefore the optimum at size 9m is exactly 3m,
  and the asymptotic best simultaneous deletion fraction is exactly 1/3.

The upper bound is stronger than a six-gap averaging argument: the
number of all gap-2, gap-4 and gap-8 edges combined is at most |U|.
Translate the omitted classes modulo 2,3,5,7 to zero, giving a mod-210
wheel of 48 allowed residues. There are 45 tagged edges for these three
gaps. An explicit endpoint routing uses distinct endpoint residues; its
inverse table is checked by ordinary Lean kernel reduction. Lifting
the routing to U is injective because equal endpoint integers imply
equal endpoint residues, then equal edge tags and starts.
Deleting all starts for the least numerous of those three gaps suffices.

For attainment, take B={0,2,6,8,12,18,20,26,30}. It omits a class modulo
2,3,5,7, and larger primes cannot be covered by nine elements.
Each of the six gap graphs has three explicitly certified disjoint edges.
For arbitrary m, place m copies at multiples of M=210*(9m)!.
Every prime <=9m divides M, preserving the omitted residue class of B,
while larger primes have too many classes. Distinct matching edges in
different blocks remain disjoint. Any deletion hitting a given gap must
hit each of its 3m disjoint edges.

The result is exact on the stated infinite subsequence; a complete
finite-size classification for all other cardinalities is not claimed.
The endpoint concerns admissible patterns and deletion, not actual primes.
Literature priority remains unestablished.

## Verification

SixGap.lean compiled locally with Lean 4.33.1, Mathlib
0df444a360eaa60ab8c11dca51a86af692955474, warnings fatal, exit 0.
The four printed endpoints wheel_bound, upper, attained, sharp_six
use only propext, Classical.choice and Quot.sound.
No sorry, admit, native_decide or custom axioms. The original
two-gap definitions and results are left intact. The new standalone
definitions use the same admissibility and hitting predicates.

The dedicated exact-head workflow checks the pinned source and axiom
reports. six_gap_replay.py independently finds the finite routing by
augmenting paths and verifies the block construction for 20 sizes.
A new CI receipt must be inspected before claiming exact-head replay.
