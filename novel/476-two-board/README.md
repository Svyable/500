# From triangular factorization to simultaneous Rota placements

A board here is its square matrix of column-normal evaluations, and a final basis is an invertible matrix C of ordered row vectors. A placement is a permutation landing on nonzero entries.

* `RotaTwo.from_plu`: for two invertible normal frames A and B, given a certificate P(A⁻¹B)=LU with P a permutation matrix, L unit lower triangular, and U upper triangular, define C=L⁻¹PA⁻¹. Then CA=L⁻¹P and CB=U. The code checks invertibility and exactly one placement on each. The hypothesis is the PLU witness, not a shared-veto claim.
* `RotaTwo.unique_pair_no_shared_cell_of_derangement` and `deranged_pair_can_be_pinned`: if the second board is the first with columns permuted by a derangement, both can be forced to one placement, but for every final basis forcing unique placements the two placements have no cell in common. These are assertions about invertible normal frames, not about reachability by a particular earlier online history.
* `RotaTwo.three_boards_not_simultaneously_unique`: three explicitly invertible rank-two frames over F₅ cannot all be forced to have one placement. The finite scalar check uses kernel reduction, not a trusted executable oracle.

[Wang–Ma's PLU theorem](https://github.com/wl-ma/MatDecompFormal/blob/81f259bf31c6e74214f7836e058f196c22af9a86/MatDecompFormal/Instances/PLU/Existence.lean) supplies exactly the missing kind of witness and is Apache-2.0 upstream. Their toolchain is Lean 4.25.0. A direct attempt on our 4.33.1 compatibility environment stops at universe inference in their `Abstractions/Strategy.lean`. No donor code is vendored, and no cross-toolchain proof status is inherited. Next: replay the donor on its own pin and move either that proof closure or a compatible Gaussian-elimination donor across one audited interface.

Local proof replay: Lean 4.33.1, Mathlib 0df444a360eaa60ab8c11dca51a86af692955474, warnings fatal, six standard-only axiom reports. Native CI uses the Lean/Mathlib pins in this folder. No priority claim.

**Rank two is now exact.** `RotaTwo.rankTwo_all_pairs` constructs the PLU witness from the first nonzero pivot over any field and composes the adapter without a PLU premise. Together with the three explicit F₅ boards, the universal number of rank-two boards one can simultaneously pin is exactly two over F₅. Arbitrary rank still needs the general pivot witness.

`RotaTwo.universally_pinnable_F5_iff` packages both directions into one exact theorem, for every menu size m (including 0): the universal final-basis pinning property is equivalent to m ≤ 2. A separate CI job replays the unmodified PLU donor on its original Lean 4.25 pin. This donor job does not by itself establish composition on our Lean 4.36 pin.
