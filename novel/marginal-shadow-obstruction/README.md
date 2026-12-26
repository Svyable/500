# Complete marginal shadows can hide exponentially many difference collisions

A four-edge orientation-cycle trade preserves every first-coordinate, second-coordinate, and sum-bin multiplicity:
\[
G=\{(0,1),(1,3),(3,0),(2,3)\},\qquad H=\{(1,0),(3,1),(0,3),(2,3)\}.
\]
Reverse the directed triangle and keep the additional edge fixed. Both X histograms are (1,1,1,1) on 0..3; both Y histograms are (1,1,0,2); both sum supports are 1,3,4,5 with unit masses. The signed differences of G are -1,-2,3,-1 (three distinct); those of H are 1,2,-3,-1 (four distinct). The unordered-edge multiset in each sum bin also agrees, so *every* symmetric endpoint weight, arbitrary p and arbitrary powers in the diagonal mass-power ledger, gives the same per-sum bin totals. This does not falsify the actual #103 criterion, which already requires distinct differences.

`tensor_same_shadow` uses native Cartesian products and the existing common integer separator from #550/#551. It yields actual integer graphs of equal cardinality 4^k, with every x,y,x+y multiplicity exactly equal at every integer value, and D cardinalities 3^k vs 4^k. At k=0 both are singleton empty-word graphs; `tensor_opposite_injectivity` proves genuine opposite injectivity for every k≥1. The omitted second moment, `second_moment_eq_card_iff`, equals edge cardinality exactly when the actual difference projection is injective. Thus a marginal-only relaxation cannot substitute for the difference-incidence constraint. No new exponent, bound, full matching resolution, or priority claim.

Dropped-premise control: the complete 3×3 graph on {0,1,2}, uniform p=1/3, has sum-bin counts (1,2,3,2,1), so the square criterion with a=33/50 has value 19·3^(-66/25)>1 (exact integer test 19^25>3^66). Its D size is5, not9. The finite arithmetic is certified; the real rational-power rewrite is elementary, not a separate Lean claim.

Independent exact signed-digit radix8 checks for k=0..6 (10922 words across both families) reproduce all three complete histograms and D cardinalities; D second moments are 6^k vs4^k. No claim that only these controls suffice. Classical tensorization and discrete-tomographic cycle switch; reuse native Mathlib and the MIT singletaps donor via #550/#551.

Frontier context (tracker https://github.com/teorth/optimizationproblems/blob/main/constants/3b.md): recorded highest lower log₂(2√3)≈1.792481 (independent Zong/Shin, native #551 transport); registered Du upper 414/227 (Palomar PALOMAR-2026-12-19-000272, pinned f085c8f90ddfc68273feee05b121a921342d963b); newer provisional Tiruviluamala 18237320364/10015618667≈1.820888051987 (Dec25 exact four-copy Q8 finite cert, https://github.com/theslyprofessor/opt-certs-2026-12/tree/2c23ad9e8aaf3cea253842fe8b0950d6d6e2f8d3/C_3b_ub_v4, pending independent replay). Neither bound is changed here. Owner #103 diagonal square criterion remains open with its actual injectivity premise.
