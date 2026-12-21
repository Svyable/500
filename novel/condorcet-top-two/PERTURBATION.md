# Moving beyond equal pair weights

This work uses the ordered top-two ballot model of Bounds.lean. Every guarantee chooses one committee before the outsider and before any completion. No theorem here settles the unrestricted 10/19 bound.

## An exact account of crossing votes

Choose any labels, with A = {0,1,2}, B = {3,4,5,6,7}. Orient A cyclically. Let F count ballots from A to B, R from B to A, and V the reverse-cycle ballots within A. Put

    G = 16 F + 43 R + 40 V.

Give each mixed triple with one A vertex weight 4 and each with two weight 11. The weights sum to 285. In the former case designate the predecessor of the unique A vertex as challenger, and in the latter designate the omitted A vertex. The weighted score against the designated challengers is exactly 150 N + G. Each ordered ballot contributes 150, 166, 193 or 190 by its type. This identity holds for arbitrary profiles.

Write L(c,S) for the number of ballots starting at c and ending in S. Define D as the weighted sum over mixed triples of the maximum excess of L(c,S) over the designated challenger's loss. The designated challenger is an outsider, so each maximum is nonnegative. One triple guarantees at least

    (150 N + G − D) / 285.

This gives 10/19 whenever D ≤ G + 14 by integrality. Every counterexample must therefore have D ≥ G + 15 for each labeling. The 14 is from the integer gap in 19 times the support, not a numerical tolerance.

## A condition on the counts alone

In the initial profile let each forward cycle arc have at least a votes. Each A row may have at most b off-cycle votes. For each B source count votes pointing to A plus those pointing to any two B targets, and require at most b. These are the Anchored conditions. Delete d ballots and add u arbitrary ballots. Permuting ballots costs nothing.

Against each mixed committee the designated challenger still spoils at least a−d votes, while every other outsider spoils at most b+u. Hence one triple guarantees at least

    (150 N + G) / 285 − max(0,b+d+u−a)

using the final electorate and its final G. If b+d+u ≤ a, any crossing ballot or reverse triangle ballot forces strict improvement. There is no equality constraint on the ten unordered pair weights. The earlier tight family has a=3g and b=2g, so up to g insertions and deletions in total are covered. A replacement costs two.

## A second sufficient condition

For every ballot exactly 36 of the 56 triples touch it. Some triple therefore touches at least 9N/14 ballots. Its score against each outsider is the touched count minus L(c,S). If each row's three largest cells sum to at most (31 N + 13)/266, this gives 10/19 by integrality. This test uses neither a partition nor a directed triangle.

## A failed shortcut and a search

The directed eight-cycle with one ballot on each arc defeats the weighted-average test for every labeling. Every triple scores five minus its internal arc count. If k directed cycle edges go from A to B then k go the other way. Each internal A edge contributes 55 to the weighted internal count, each internal B edge 12, and each crossing edge 38. Thus the weighted score is 1425 − 55(3−k) − 12(5−k) − 76k = 1200 − 9k. Since k is positive, even the best split misses the target 1200. Three separated vertices nevertheless guarantee 5/8. The Python check enumerates all 56 splits. The two orientations within A yield the same weighted worst score.

The independent search in attack.cpp uses 1,200 deterministic starts from random and perturbed tight profiles, including unequal weights and crossings. The search target is a maximum score at most floor((10 N − 1)/19). Failure to find an example is heuristic evidence only.
