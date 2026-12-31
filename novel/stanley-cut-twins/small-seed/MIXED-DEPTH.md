# Mixed depths fill the 15- and 16-cut gaps

Written ordinary-tree construction. Lean algebra is staged in Lift.lean; the full graph-level family is not claimed to be kernel-accepted. No claim of minimum order, literature priority, or a solution to the unrestricted Stanley conjecture.

For a rooted tree let its cut polynomial weight a cut by t and its root component of size s by z^(s−1), with the other components recorded by size variables. Identifying two roots multiplies these polynomials. Closing a root weight replaces z^(s−1) by x_s via the additive map D, which commutes with the cut variable. Attaching a child via a new root edge acts by J(x)=zx+tD(x).

Given equal-order rooted pairs A,B and C,D with polynomial discrepancies divisible by t^r and t^s respectively, take the two arrangements AC | BD versus AD | BC, where adjacent letters mean identifying their roots. For any additive map T,
```
T(ac)T(bd) − T(ad)T(bc)
  = T((a−b)(c−d))T(bd) − T((a−b)d)T(b(c−d)).
```
When T commutes with cut grades, the right side has the factor t^(r+s). In the rooted construction use T=J and attach both wedges to a single fresh root. The t-free part in the two new attaching edges cancels because ac·bd=ad·bc; equivalently use a fresh edge variable before identifying it with t. This adds one factor of t. For the final ordinary construction join the two wedge roots by just one edge: the kept part cancels, and the cut part is t times the determinant with T=D. Thus rooted mixing sends (n_a,r),(n_b,s) to (2(n_a+n_b)−1,r+s+1). The final bridge instead has 2(n_a+n_b)−2 vertices and equal ordinary cut decks through r+s cuts.

Nonisomorphism is separate. A rooted tree is determined by the multiset of rooted branches at its root. Write the four branch multisets as X,Y,Z,W. The branch multiset X+Z cannot equal either X+W or Y+Z by cancellation, since Z≠W and X≠Y. This proves rooted nonisomorphism after mixing. For the final bridge, deleting it separates two equal-sized halves; it is the only edge doing so, since any other edge lies inside one half and leaves strictly fewer vertices on one side. A graph isomorphism would have to preserve the bridge and match rooted halves, already excluded by the same cancellation.

## Explicit seed schedule

A pair (n,r) has n vertices per rooted tree and agrees through r−1 cuts. Start with the path on three vertices rooted at an end versus its center (3,1), the six-vertex C/D seed (6,2), and the eleven-vertex A/B seed (11,3) from the existing small-seed work. Their initial rooted agreements are unchanged.

| Pair | Source | Vertices | Difference divisible by |
| --- | --- | ---: | ---: |
| Q4 | mix (3,1) and (6,2) | 17 | t^4 |
| Q5 | mix (6,2) with itself | 23 | t^5 |
| Q7 | mix (11,3) with itself | 43 | t^7 |
| Q8 | mix (11,3) and Q4 | 55 | t^8 |
| Q9 | mix (11,3) and Q5 | 67 | t^9 |

The bridge Q7 × Q8 has **194 vertices** and agrees through **15 cuts**, versus the predicted minimum **1,150**. The bridge Q7 × Q9 has **218 vertices** and agrees through **16 cuts**, versus **1,534**. See [Conjecture 15 in the original paper](https://arxiv.org/pdf/2002.08186#page=11). These mixed small-seed witnesses need not be subcubic; the conjecture does not require subcubic trees.

For an independent arithmetic check, the truncated ordinary cut-deck recurrence agreed through grade seven for both pairs, with 94,345 and 116,015 distinct size partitions at grade seven, summing respectively to 1,772,867,299,104 and 4,076,928,560,988 cut masks. These are bounded checks only; the divisibility argument is what reaches grades 15 and 16. The Lean acceptance gate is a named endpoint for ordinary unrooted nonisomorphism and equality of actual cut multiplicities through both claimed grades.
