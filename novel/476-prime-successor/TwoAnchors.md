# Uniform second-round bound via two low-visit slots

Written extension of [#119, Uniform.md at 07b88de](https://github.com/Svyable/500/blob/07b88de26ea7b02efbc0ebcab2488fab84cd5df8/novel/476-prime-successor/Uniform.md). AI-assisted, pending independent mathematical review and Lean assembly. This is a separate stronger argument than the $n^2/500$ determinant route in this branch. It explicitly uses the three-slot calculations of #119. No novelty claim.

**Proposed theorem.** For every odd prime $p$ in rank $p+1$ over a field of characteristic $p$, after seeing two bases with the first already placed, at least $\lceil p^2/14\rceil$ second permutations have online winning continuations.

Use the notation, projections and normalized three-slot test $Q$ of the cited proof. We replace the light-cell cutoff and justify every changed count. Slots used moderately often can be compared to two cheap slots separately, even if they cannot be compared to one another.

For $p=3,5$ use the single-veto result, and for $7\le p\le23$ use $2p-2\ge p^2/14$. Hence $p\ge29$. Suppose $s=|S|<p^2/14$ for the signed support. As in #119 let $d=(2M-A)/(4M)$, with $d=0$ already settled by quadratic_scores.

## A larger light set

Write $v_{xi}$ for visits to cell $(x,i)$ from $S$. Each row and column sum of $v$ is $s$. Call a cell light if $v_{xi}\le p/2$, and cheap if $v_{xi}\le p/10$. Fewer than $p/7$ cells per line are nonlight, and fewer than $5p/7$ are noncheap. In particular each row has at least three cheap slots.

Fix row $x$ and distinct slots $i,j$ with one light and one cheap in that row. Write $E_y=D_{yi}+D_{yj}-2d$ for all labels $y$, where $D_{yi}=B_{yi}Y_{iy}$. At least $p-v_{xi}-v_{xj}\ge2p/5$ other labels are absent with $x$ in both orders. By empty_pair they have $E_y=-E_x$. If $E_x\ne0$ every unordered pair of these labels must be realized on these two slots, since their sum is nonzero. But
$$2s\ge(2p/5)(2p/5-1)>p^2/7$$
for $p\ge29$. Thus $E_x=0$. Comparing three cheap slots in pairs, then comparing each light slot with a different cheap one, proves $D_{xi}=d$ on every light cell.

For two rows $x,y$ there are more than $1+5p/7$ common light slots. One of these, say $j$, is cheap for $x$ by the bound on noncheap cells. For any other common light slot $i$, among common light slots $k$ at most $v_{xi}+v_{xj}\le3p/5$ are occupied by $y$ when $x$ is at $i$ or $j$. A remaining $k$ gives squared cross ratio one between $i,k$ and $j,k$ by two_slots, with the identity automatic on repeated slots. Dividing gives the same conclusion for $i,j$. Chaining through the cheap slot covers every common light pair. The reference-row normalization of #119 now applies since any three rows have a common light slot. Light entries are signs with inverse partners $d$ times those signs.

## Three labels

For any triple of labels there are $L>1+4p/7$ common light slots. Split them by signs up to simultaneous negation into four classes of sizes $t_j$, padding by zeros. A nonzero all-ones test would force at least
$$\sum_j t_j(t_j-1)(t_j-2)\ \ge\ L(L/4-1)(L/4-2)>p^2/14$$
placements. The first inequality follows by Cauchy on $\sum t_j^3\ge(\sum t_j^2)^2/L$ and $\sum t_j^2\ge L^2/4$, since $L>17$. The classes are disjoint on the ordered slot triple of the fixed labels. Thus $(1+3d)o=6d^2$ as in #119.

For $d=1$ take a nonlight cell and two other labels light at its slot. That distinguished slot is outside the common light set. By the two tests of #119 section 5, unless the distinguished entry and inverse partner are equal signs, every class forces at least one order, costing
$$s\ge\sum_j t_j(t_j-1)\ge L^2/4-L>p^2/14.$$
For $p=29,31$ use respectively $L\ge18,19$, giving lower bounds $63$ and $71.25$. For $p\ge37$ substitute $1+4p/7$. Even if the forced order changes with the class, the two slots occupied off the distinguished slot recover the class. Thus all entries are equal signs with their inverse partners. Apply [the certified #101 bound](https://github.com/Svyable/500/commit/49551ee150d74af0a21558a936b743f6e56d974a), $48s\ge(p+1)^3$, a contradiction.

For $d\ne1$ suppose a triple has $b\ge2$ nonempty classes. Fix a slot of a smallest nonempty class. In each other class the distinguished column is nonconstant relative to its repeated columns. Each of the two majority labels at the distinguished slot forces a distinct order by the nonconstant test of #119 section 6. If $R$ slots lie in the other classes, the cost is at least
$$2(R^2/(b-1)-R)\ge 3L^2/8-2L>p^2/14,$$
using $R\ge(b-1)L/b$ and $b\le4$. Thus each triple has only one class. Every light rectangle extends by a third row light in both slots. Normalize all light entries to one as in #119.

## Finishing with one and two defects

For any nonlight cell select two other labels light at its slot. The $L(L-1)>s$ ordered common light pairs force both tests of #119 section 6 to vanish. The required opposite two-slot absence holds because $L>p/2$ exceeds the visits to the chosen ordinary cell at the distinguished slot. Thus the one-cell algebra there applies unchanged. Equivalently use the matrix $D$ of [UniformQuadratic.md](UniformQuadratic.md), section 3, in this all-ones normalization. A nonordinary cell must have $d=-1$ and entries $(1/2,-4/3)$. Indeed when the product is $d$, the opposite equation forces $u=db$ in that note's notation, so $b=\pm1$, and the off-diagonal test excludes $-1$ for $d\ne1$.

Two such exceptions in a column force a nonzero test $-1/3$ by #119, again with $L(L-1)>s$ common light pairs using a third light row. Yet a column with zero or one exception has product sum $d$ or $-2/3$ respectively, neither equal to one. This contradiction proves the proposed bound subject to the stated written dependencies.

For the polynomial inequalities above, subtract $p^2/14$ after inserting $L=1+4p/7$. The ordered-triple and two-order margins have positive coefficients in $p-29$, and the single-order margin has positive coefficients in $p-37$. No limiting estimates enter the finite cutoffs.
