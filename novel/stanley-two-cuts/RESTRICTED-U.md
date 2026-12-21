# A quadratic family of collisions for the restricted U-polynomial

**Counterexample to Conjecture 15 of [Aliste-Prieto, de Mier and Zamora](https://arxiv.org/abs/2002.08186).** There are two nonisomorphic subcubic trees on 255 vertices with the same restricted polynomial U₁₄. The conjectured minimum is 6·2⁷−2 = 766. This proves an upper bound on the minimum. Its exact value remains undetermined here.

[A short determinant proof](BOOK.md) also shows exactly where each pair first separates.

## The construction

Write [A,B] for a new root with two child trees. Start with the three-vertex path rooted at the middle (A) and at an endpoint (B). Replace the pair simultaneously by

    X = [[A,A],[B,B]]
    Y = [[A,B],[B,A]].

Repeat three times. Rooted nonisomorphism persists because a pure pair cannot match a mixed pair. Each new root has two children of equal order, hence it is the unique centroid. An unrooted isomorphism has to send this vertex to its counterpart, so rooted nonisomorphism suffices after the first step.

| Rounds | Vertices | Equal through cuts | First unequal weighted sum |
|---:|---:|---:|---:|
| 1 | 15 | 2 | −18 |
| 2 | 63 | 6 | −648 |
| 3 | 255 | 14 | −839808 |

The last column is an independent exact integer check at one additional cut, weighting every forest by the product of its component orders. In particular these trees do not disprove Stanley's unrestricted tree conjecture.

## Why the number of cuts doubles

Keep the root component distinguished. In a branch with an incoming edge count that edge among the choices. If it is deleted, record the root component among the closed components and return open size zero. If two rooted trees agree through k cuts, so do the branches with their incoming edges, since deleting this edge costs one more cut.

Suppose A and B agree in this rooted sense through k. Consider a four-slot array with top row A,A and bottom row B,B, and compare it to the one with the right column exchanged. The rows are the two new child trees. Account separately for the two edges from the new root to those rows.

Call a slot cheap if it uses at most k cuts including its incoming edge. The cheap states in A and B can be matched with multiplicity. For a total budget of 2k+2 use the following reversible rules.

1. If both right slots are cheap, match them in place.
2. Otherwise, if both left slots are cheap, exchange the rows together with the two row-edge choices, then match the left slots in place.
3. Otherwise each column uses at least k+1 cuts. Both row edges must be kept. Exchange the right slots themselves. All open components join at the new root, so the grouping has no effect.

In each case the inverse uses the same case. The root order and every closed component order are preserved. The Lean proof implements the cancellation by summing an antisymmetric difference over the two columns.

Thus k starts at 0 and becomes 2k+2, while N starts at 3 and becomes 4N+3. At each level N+1 = (k+2)². For any m ≥ 1 choose the first level with k ≥ m. Then k+2 ≤ 2(m+1), giving Φ(m) ≤ 4(m+1)²−1. Equality of the restricted polynomials here uses the convention of at most m+1 components, equivalently at most m deleted edges.

## What Lean checks

* PathTwins.lean defines binary trees with empty slots, unordered rooted isomorphism, size and the strict centroid test. PathCuts.lean additionally checks an exponential family for two cuts, with identical root-to-vertex words of subtree and child sizes. The family has 4^k members on 32k+7 vertices.
* CutSum.lean defines the forest enumeration and proves a cancellation lemma. The empty slot has one neutral state. Each actual vertex joins the open child components and contributes one vertex. Each nonroot vertex independently keeps or deletes its incoming edge. The whole-tree enumeration gives the root no incoming edge. Consequently each edge subset appears once, with repetitions of identical states retained.
* Amplify.lean proves the doubling step for arbitrary state lists. Tower.lean checks the recurrence, the size identity, nonisomorphism, the strict centroid inequalities and equality of all partition coefficients at the stated depth. The coefficient is an integer sum of indicators for a component histogram after closing the root. The extra increment in the closing operation is ignored, since the cost test precedes closing.
* AllDepths.lean proves the quadratic bound for every positive cut depth in this model.
* The interpretation of this binary-tree model as ordinary graphs, uniqueness of the strict centroid, and correspondence with the published polynomial are mathematical arguments outside Lean. No SimpleGraph translation or priority claim is included.

The other file names in this directory concern a different approach to Stanley's question. This development imports only Init and its own modules.

Run `bash check-path-twins.sh` with Lean 4.19.0 and Python 3.10 or later. The Python controls enumerate actual one- and two-edge deletions through four levels of the path family, and independently evaluate the restricted polynomial for the tower. The Lean proof establishes equality for every partition without relying on those controls.
