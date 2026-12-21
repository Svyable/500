# Restoring the singleton parts

**Result.** For a tree with a unique centroid and every branch at that centroid of order at most seven, the one-edge and complete two-edge decks determine all strict nesting counts by subtree order. No arithmetic separation condition or restriction on repeated orders is needed for this conclusion. It covers all unique-centroid trees through order 16. Under the repeated-star hypothesis of the [previous result](README.md), its child-table argument then identifies the entire tree among all trees.

The one-edge deck detects the hypotheses. This is a partial result on Stanley's question. It does not claim that a two-edge deck always determines a tree or that order seven is a sharp cutoff.

## From the cut data to the Lean hypotheses

For trees T and U with the same decks, let d(i,j) be the difference in the number of order-i subtrees strictly inside order-j subtrees, **including order one**. Work only with i < j and set the diagonal to zero. Each j-subtree has exactly j−1 proper descendants, hence each column sums to zero. Both histograms agree and the maximum order is at most min(7, floor((n−1)/2)).

Take a ≤ b ≤ c summing to n. As in the [slot count](README.md), assign equal-sized components to named slots in every possible way. The histogram terms cancel.

* If 2c > n, the centroid must be in c. Subtracting disjoint losses from nested gains gives d(a,a+b) + d(b,a+b) = d(a,b). With a = b the two outside slots are distinguishable and the loss is zero.
* If 2c ≤ n, no two slots together fit inside a fringe subtree. All losses add to zero, giving d(a,b) + d(a,c) + d(b,c) = 0.

These are exactly the equations used in Singleton.lean. The finite proofs specialize them for 5 ≤ n ≤ 18. Smaller trees have no relevant pair. For n ≥ 19 descend on the outer order. A split uses only larger outer orders. On the other boundary three distinct supported orders sum to at most 5+6+7 = 18, so the equation either has an absent part or a tie.

## Why order 15 needs geometry

The signed table below has zero column sums and zero effect on every triple, as checked directly in singleton.py.

| (inner, outer) | difference |
| --- | ---: |
| (1,6), (3,5), (4,6), (6,7) | +1 |
| (2,5), (2,6), (5,6), (5,7) | −1 |

The proof only needs the last three large-order entries. The linear identities force d(5,6) = d(5,7) = −d(6,7). Write k = d(6,7). For each tree write E for its nesting table and m,r for the common counts of orders 5,7. Subtrees are nested or disjoint.

1. E(6,7) ≤ r because two order-six subtrees cannot fit inside a seven.
2. The sevens and the fives outside all sevens are disjoint and avoid the centroid, so 7r + 5(m−E(5,7)) ≤ 14.
3. Among fives, the intersection of those in sixes and those in sevens has at most E(6,7) members. Each such five lies in a chain 5 ⊂ 6 ⊂ 7 and the six contains at most one five. Hence E(5,6)+E(5,7)−E(6,7) ≤ m.

If k is positive, apply (3) to U and (1) to T to obtain m−E_T(5,7) ≥ 3k−r. Then (2) for T gives 14 ≥ 15k+2r, impossible. Interchange the trees for negative k. This eliminates the obstruction.

## Audit scope

Lean proves the packing implication and the full algebraic inversion from the stated identities and inequalities. The tree-to-equations argument above is on paper. The separate Python enumeration compares actual decks for 155,846 unlabeled unique-centroid trees of orders 3–18, including orders beyond the theorem's branch bound. This check is independent of the Lean solver and reuses the rooted-tree generator from the previous test. Run lean Singleton.lean and python3 singleton.py here.
