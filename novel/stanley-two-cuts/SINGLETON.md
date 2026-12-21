# Restoring the singleton parts

**Result.** For a tree with a unique centroid and every branch at that centroid of order at most eight, the one-edge and complete two-edge decks determine all strict nesting counts by subtree order. No arithmetic separation condition or restriction on repeated orders is needed for this conclusion. It covers all unique-centroid trees through order 18. Under the repeated-star hypothesis of the [previous result](README.md), its child-table argument then identifies the entire tree among all trees.

The one-edge deck detects the hypotheses. This is a partial result on Stanley's question. It does not claim that a two-edge deck always determines a tree or that order eight is a sharp cutoff.

## From the cut data to the Lean hypotheses

For trees T and U with the same decks, let d(i,j) be the difference in the number of order-i subtrees strictly inside order-j subtrees, **including order one**. Work only with i < j and set the diagonal to zero. Each j-subtree has exactly j−1 proper descendants, hence each column sums to zero. Both histograms agree and the maximum order is at most min(8, floor((n−1)/2)).

Take a ≤ b ≤ c summing to n. As in the [slot count](README.md), assign equal-sized components to named slots in every possible way. The histogram terms cancel.

* If 2c > n, the centroid must be in c. Subtracting disjoint losses from nested gains gives d(a,a+b) + d(b,a+b) = d(a,b). With a = b the two outside slots are distinguishable and the loss is zero.
* If 2c ≤ n, no two slots together fit inside a fringe subtree. All losses add to zero, giving d(a,b) + d(a,c) + d(b,c) = 0.

These are exactly the equations used in Singleton.lean. The finite proofs specialize them for 5 ≤ n ≤ 21. Smaller trees have no relevant pair. For n ≥ 22 descend on the outer order. A split uses only larger outer orders. On the other boundary three distinct supported orders sum to at most 6+7+8 = 21, so the equation either has an absent part or a tie.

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

## Two further packing arguments

For orders 17 and 18 let k = d(7,8). Reverse the trees if necessary so that k > 0 in a putative nonzero direction. Linear elimination in Lean gives d(6,7) = −k at 17 and −2k at 18. At 17 it also gives d(6,8) = d(4,8) = 0 and d(4,6) = k.

Write a,b,c,r for the counts of orders 4,6,7,8. In either tree E(7,8) ≤ min(c,r) and E(6,7) ≤ min(b,c). The eights and the sevens outside them give 7(c−E(7,8))+8r ≤ n−1. Since U has at least one outside seven and T has at least one eight containing a seven, this forces r = c = k = 1. Order 18 is now impossible because U would need two sixes inside one seven.

At 17, T has its seven inside its eight and no six inside its seven. A six and a seven in the same eight must be nested, so E(6,8)+E(7,8) ≤ r+E(6,7). Consequently neither tree has a six inside an eight. U has a six inside its seven, so b ≥ 1. In T inclusion-exclusion gives E(4,6)+E(4,8)−E(6,8) ≤ a, since a six can contain at most one four. Thus in U at least one four lies outside both the sixes and the eights. This needs at least 4+6+8 = 18 vertices away from the centroid, but only 16 are available. The general union inequality in Lean counts each eight, each six outside the eights and at least a−E(4,6)−E(4,8) remaining fours.

## Audit scope

Lean proves the packing implication and the full algebraic inversion from the stated identities and inequalities. The tree-to-equations argument above is on paper. The separate Python enumeration compares actual decks for 155,846 unlabeled unique-centroid trees of orders 3–18. This check is independent of the Lean solver and reuses the rooted-tree generator from the previous test. Run lean Singleton.lean and python3 singleton.py here.
