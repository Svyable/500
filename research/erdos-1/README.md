# Erdős 1 · Finite sum-distinct sets

The input is a strictly increasing list of n positive integers bounded above by N,
including N itself when present. Each subset contributes once to the list of
sums, including zero for the empty subset. Repeated values in that list are
forbidden. This is a standalone Lean encoding, with no Mathlib or FC imports.

| Declaration in DistinctSums | Result |
| --- | --- |
| leastFive, classifyFive | Existence iff N ≥ 13. At 13 the only sets are {3,6,11,12,13} and {6,9,11,12,13}. |
| leastSix, classifySix | Existence iff N ≥ 24. At 24 the only set is {11,17,20,22,23,24}. |
| nineUpper | The set {77,117,137,148,154,157,159,160,161} works. Exclusion through 160 is outside this proof. |

## Why the search is exhaustive

Store one bit per attainable sum. Adjoining x leaves the old sums and adds a
copy shifted up by x. Translation preserves distinctness within the copy, so
the only new collision is an intersection between the two blocks. The lemma
`bit` identifies the support exactly and `step` proves the equivalence in both
directions. The mask alone loses multiplicities. We start at the empty list
and extend only collision-free tails. Deleting the smallest element of a
solution always gives such a tail. Hence `cover` proves that no solution is
lost. For six elements, `liftScan` transports every candidate to a search
carrying the mask explicitly. `addLayer` splits by largest element, with a
base interval through 13 and single layers from 14 through 24. No layer is
lost. Each survivor used for attainment is checked separately.

## Scope and provenance

These are known finite values and extremizers, see [Table 5](https://www.cecm.sfu.ca/~pborwein/PAPERS/P170.pdf#page=14).
The [MathBounty listing](https://mathbounty.com/problems/1) prompted the five-
and nine-element checks. It references Sepolia. No payout or priority claim.
[Formal Conjectures](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/1.lean)
already proves the five-element minimum. This code does not supply a formal
transport to its Finset predicate or settle the asymptotic question.

Run `bash check.sh` here with the pinned toolchain. It checks theorem axioms,
replays the module with leanchecker and tests rejection after deleting one
of the two five-element minimizers.
