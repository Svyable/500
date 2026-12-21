# Recovering trees from cuts without singleton parts

A partial result for [Stanley's conjecture](https://www.proofatlas.ai/open-problems/) (rank 499 in the December 19, 2026 edition). The result uses just the order n, the one-edge deck and those two-edge deletions whose three components all have order at least two. Both decks are multisets of unordered component orders. By [Stanley's power-sum expansion, Theorem 2.5](https://doi.org/10.1006/aima.1995.1020), these are read off from the chromatic symmetric function, as the sign is fixed by the number of parts.

**Theorem.** Root a tree at its unique centroid. Write S for its set of nonleaf fringe orders (subtree sizes at nonroot vertices, omitting 1). Suppose

1. no three distinct members of S sum to n, and
2. every order occurring more than once in S's underlying multiset occurs only at roots of pendant stars (all their children are leaves).

Then the reduced data identify the tree among all trees. With just condition 1 they determine all strict ancestor counts between nonleaf orders. The first failure of this latter recovery without condition 1 among unique-centroid trees is **n = 9**, even with no repeated nonleaf orders.

For instance take any rooted skeleton with at least three branches. Working from the bottom up, pad each nonroot vertex with leaves so its fringe order is a distinct even integer. Pad the root to odd order greater than twice the largest branch. This allows arbitrary depth and branching. One can also use arbitrarily many copies of any pendant star of even order, keeping the other orders distinct and different from the repeated orders.

## Proof

The smaller sides of edge splits are exactly the orders away from the centroid. No half split occurs, so any competitor also has a unique centroid. Let m be the nonleaf histogram and E(i,j) count pairs of nonroot nonleaf vertices of orders i,j with the former strictly below the latter. Entries are zero unless i < j and both are in S.

For a < b in S put c = n − a − b ≥ 2. Give the three parts named slots of sizes a,b,c. Multiply their observed multiplicity by the factorials of the part multiplicities to count all assignments to these slots. For each of the three unordered slot pairs x,y the contribution is

    m(x)(m(y) − [x=y]) − E(x,y) − E(y,x) + E(x,x+y) + E(y,x+y).

Indeed, if the centroid occupies the remaining slot, the two cuts detach disjoint subtrees. Count all ordered distinct choices for these two slots and remove nested choices. The other possibility for the two components away from the centroid is a nested cut with outer order x+y. Either slot can be the innermost component. Summing over the three choices of centroid slot counts each assignment once. Subtracting the known histogram terms gives exactly the signed signal in Lean.

Recover E(a,b) in decreasing order of b. All three sums a+b, a+c, b+c exceed b since 2b < n. Thus the gains are known. If c is absent, only E(a,b) remains in the losses. Otherwise c equals a or b by condition 1, leaving twice E(a,b). This proves the inversion including ties.

Condition 2 now transfers to a competitor since any nonstar has a nonleaf child. Include the root as outer order n and write F(a,n)=m(a), F(a,b)=E(a,b) otherwise. If C counts immediate nonleaf children by order, grouping descendants by the first step gives

    F(a,b) = C(a,b) + Σ_{a<t<n} E(a,t) C(t,b).

For a repeated t the summand vanishes, and for a unique t the product counts exactly the descendants through that child. Descending in a recovers C. Build the rooted tree from the top, using the indicated child multiset for each unique order and stars for repeated orders. At a vertex of order b the remaining b−1 minus the sum of its nonleaf child orders is the number of leaf children. This recovers the entire tree.

## The boundary

Below nine, three distinct integers at least two cannot sum to n. At nine take the two lists of nonroot subtree orders in preorder

    1 1 2 1 4 3 1 1
    1 3 2 1 4 1 1 1

A vertex of order j starts a block of length j. The first tree has a 3 inside the 4, the second has a 2 inside the 3. Both give only the triple (2,3,4), twice. The triple (1,3,5) occurs six times versus seven when singletons are restored. This is a collision for the reduced information only.

## Verification and limits

* Recover.lean proves the inversion, transfer of rigidity and uniqueness of the child table given the first-step identities, and automatic separation below nine. The counting interpretation, centroid facts, first-step identities for actual trees and passage from tables to graph isomorphism are proved above on paper. There is no Lean formalization of the chromatic symmetric function here.
* Small.lean checks the explicit collision by kernel reduction using preorder intervals. Minimum and maximum encode the sorted triple since the sum is nine.
* check.py generates unordered child multisets recursively, rooting only at a strict centroid. It checks the slot formula directly and compares all reduced decks through order 16. Run with Python 3.10+.
* Run lean Recover.lean and lean Small.lean with the pinned toolchain. No external packages.

[Aliste-Prieto, de Mier and Zamora](https://researchers.unab.cl/en/publications/on-the-smallest-trees-with-the-same-restricted-u-polynomial-and-t/) study collisions retaining all parts through bounded degree. [Centroid-layer criteria](https://itsdavis.com/solved-conjectures/docs/research-results/stanley-tree-subdivisions/centroid-layers/) use fuller information. The distinction here is inversion with all singleton-containing triples deleted. No priority claim or resolution of unrestricted Stanley is intended.
