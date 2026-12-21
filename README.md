# When is the 10/19 top-two guarantee tight?

Consider eight candidates split into a triangle and a block of five. Each voter reports an ordered pair of distinct candidates in the same block. All six directed triangle counts are arbitrary. Each unordered pair in the five-block has the same total count g, divided freely between its two possible orders. Fix the committee before the rest of the rankings are revealed.

**Theorem.** Some triple guarantees at least 10/19 of the electorate against every outsider, for every completion. For a nonempty electorate the optimum is exactly 10/19 if and only if the triangle is a directed three-cycle with 3g votes on each arc. All ten directional splits in the other block are free. Every other triangle admits a strictly better guarantee.

This extends the uniform cyclic five-block case of [Svyable/500 #263](https://github.com/Svyable/500/pull/263). The general eight-candidate conjecture still permits cross-block votes and unequal pair totals. The [ProofAtlas task](https://www.proofatlas.ai/collaboration/condorcet-winning-sets-equality-overthrow/) supplied the proposed constant and the earlier example. No priority claim is made.

## Auditing the score

A ballot counts for a committee against c exactly when its first choice belongs to the committee, or its second choice belongs and the first differs from c. This is the minimum over completions because an unreported c can be placed immediately after the two reports. The worst completion may depend on the committee and outsider.

The formalization works directly with the counts. A chosen set touches the ordered pairs having at least one endpoint selected. An outsider spoils exactly the pairs it sends into the set. Let T be triangle mass and N = T + 10g. At triangle vertex i write pᵢ for outgoing mass, dᵢ for incident mass, and sᵢ for pᵢ plus the smaller incoming count. Thus sᵢ is its guaranteed singleton support against a triangle outsider.

The four disjuncts of Rigidity.Attain are the four committee shapes. The integer threshold q represents q/19 votes. For zero, one, two and three triangle members respectively the five-block contributes 9g, 7g, 4g and 0 touched votes. A singleton triangle member contributes dᵢ against a five-block outsider and sᵢ against the worst triangle outsider. Two triangle members touch all T ballots and the omitted vertex i spoils pᵢ. With zero triangle members only five-block outsiders can lower support. With three, support is T. Diagonal entries are unused. All-zero counts are included as a degenerate equality of integers.

## Proof

Choose two five-block vertices such that every outside vertex sends at most 3g/2 into the pair. Otherwise every pair has a common predecessor sending more than g/2 to each. Take a common predecessor c of 0 and 1. Among the remaining vertices d and e, the only possible common predecessor of c and d is e, and conversely for c and e. This would give opposite strict majorities on a single edge.

Suppose no triple strictly beats H = 10N/19. Extending this pair by a third five-block vertex gives H ≥ 13g/2. Adding a triangle vertex i instead gives

    sᵢ ≤ H − 7g    or    dᵢ ≤ H − 11g/2.

Taking two triangle vertices and one five-block vertex gives

    T + 4g − pᵢ ≤ H    or    T + 3g ≤ H.

For g > 0, the range 9T ≤ 43g is impossible. Indeed all pᵢ ≤ H − 11g/2 by the first alternative pair. A maximum-degree vertex has dᵢ ≥ 2T/3. In this range H ≥ 13g/2 and 9T ≤ 43g imply both dᵢ > H − 11g/2 and dᵢ − max pⱼ > H − 7g. This contradicts the singleton inequalities since sᵢ ≥ dᵢ − max pⱼ.

Hence 19pᵢ ≥ 9T − 24g for every i. Summing yields T ≤ 9g. If T < 9g then every pᵢ > H − 7g and a maximum-degree vertex again violates both singleton inequalities. Consequently T = 9g and all pᵢ = 3g. If g = 0, choosing the entire triangle settles the claim directly.

Any vertex receiving positive mass from both neighbors must now receive at most 3g/2 in total. Otherwise its singleton inequalities both fail. If such a vertex exists, its two neighbors each send at least 3g/2 to one another. At least one of them also receives 3g/2 or more from the original vertex, a contradiction. Each vertex has at most one incoming neighbor, so the triangle is a directed cycle. Conversely that cycle caps every mixed triple at 10g. The unmixed triples touch at most 9g. Two triangle vertices and one five-block vertex guarantee 10g.

## Verification

Run `lake build` and `lake comparator --config condorcet-comparator.json` with the pinned Lean toolchain. The workflow also invokes the bundled con-ron and Nanoda kernels. Challenge.lean contains the three comparison statements with intentional placeholders. Solution.lean contains the complete proofs. The optional Python audit recomputes support from individual ordered ballot types across all 56 committees.
