# How many second placements leave a winning online Rota game?

In dimension $p+1=2m$ over **any field of prime characteristic $p\ge5$**, prescribe any ordering of the first basis and reveal an arbitrary second basis. At least

$$
(2m^2+2m-2)((m-1)!)^2
$$

different orders for the second basis leave a winning online continuation. The choice is made before later bases are known. At every later round $k$ the opponent may forbid fewer than $\prod_{j=1}^{2m}\lceil j/k\rceil$ permutations, adapting the basis, the row index and the bans to the history. See [the schedule](Adaptive.md). The improved schedule also applies over the local rings covered by [prime_veto_iff](RingAdaptive.lean).

In dimension four over every field of characteristic three the exact uniform answer is **nine**, both with and without later vetoes. The opponent can exclude eight permutations of the second basis and one of the third, with no last-round veto. There is an input on which banning nine second permutations prevents a win even without later bans.

| Field | Rank | [Quadratic](https://github.com/Svyable/500/pull/125) | [Previous adaptive](https://github.com/Svyable/500/pull/141) | New guarantee | Upper bound from repeating a basis |
|---|---:|---:|---:|---:|---:|
| Characteristic 3 | 4 | 6 | 6 | **9** | 9 |
| Characteristic 5 | 6 | 15 | 80 | **88** | 265 |
| Characteristic 7 | 8 | 28 | 1,260 | **1,368** | 14,833 |
| Characteristic 11 | 12 | 66 | 1,108,800 | **1,180,800** | 176,214,841 |

## Why the count increases

Normalize the first basis to the identity. Let $B$ be the transition matrix and $S$ the permutations of the second basis with nonzero signed completion score. A nonzero score supplies a strategy, and counting a zero score as a loss would be unjustified. Write $D_{xi}=B_{xi}(B^{-1})_{ix}$. Each row and column sums to one.

[TwoImages](TwoImages.lean) supplies two facts. If $x\ne y$, $i\ne j$ and $D_{xj}+D_{yi}\ne0$, then some $r\in S$ has $r(i)=x,r(j)=y$. On any three slots a supported permutation has a different supported rearrangement fixing all other slots. Thus each occupied two-image fiber contributes at least $Q=((m-1)!)^2$ by the recursive count. For a fixed label $x$, the fibers $F_{xi}=\{r\in S:r(i)=x\}$ partition $S$.

* **Balanced rows.** If every value present in a row occurs at least $m$ times, each nonconstant row has two equally frequent values summing to 2. Two slots carrying distinct values cannot both lack a label that can be placed in every remaining slot. Otherwise a second row distinguishing them, supplied by the column sums, would exhibit two cancellations forcing $2+2=0$. The argument still works after excluding any one slot from the search. [BalancedGain](BalancedGain.lean) therefore obtains two distinct fibers of size at least $(2m-1)Q$ and $2m-2$ others of size at least $mQ$. Constant rows throughout are easier.
* **A rare value.** In the tight two-valued case a value occurs $m-1$ times. For each of those positions, deleting its slot and label leaves $m+1$ copies of the other value. If no label can be placed everywhere, [BinaryCounts](BinaryCounts.lean) uses the row and column sums modulo $p$ to force $m+1$ corresponding labels. The predicted count lies strictly between 0 and $p$, so it is determined as an integer. Every pair in this square of slots and labels occurs.
* **Why the square gives one extra unit.** If a slot of the square ever takes an outside label, it sees $m+2$ choices. Otherwise the square is preserved by every permutation in the fiber. Triple exchange on two inside slots and one outside slot forces the inside transposition. After one additional image is fixed there are still $m$ choices inside the square where ordinary exchange would have given $m-1$. [HighDegree](HighDegree.lean) obtains at least $(m+2)Q$ either way. Summing gives $((m-1)(m+2)+(m+1)m)Q$. [RareGain](RareGain.lean) also handles less frequent values, singleton values and rows with three or more values.

[SecondGain](SecondGain.lean) proves the improvement over the previous adaptive bound is exactly $(m-1)Q$, proves strict comparison with $p(p+1)/2$, and transfers the count to actual winning permutations in both games.

## Why nine is sharp in characteristic three

If at most eight supported permutations exist, the numbers $N_{xi}=|F_{xi}|$ have every line sum at most eight. An occupied fiber has size at least two by exchange on its other three slots. A cell of cost at most two forces the values in its deleted row and column to be negatives of one another as sets. A missing cell has entry 1 and stronger cross equalities. [FourNine](FourNine.lean) classifies these possibilities over $\mathbf F_3$. Only a star remains, with one row and column of ones and every other entry $-1$.

In a star all entries of $B$ are nonzero. Each nonzero element of $\mathbf F_3$ is its own reciprocal. Add the two off-diagonal equations of $BB^{-1}=I$ connecting the special row and any other row. The summands cancel off the special column, leaving a nonzero term there. [FourStar](FourStar.lean) formalizes the contradiction. [Ternary](Ternary.lean) proves the uniform lower bound and both optimality equivalences.

For extension fields, [FourProject](FourProject.lean) reduces the small-support case to exactly the same star pattern via linear projections. The reciprocal argument no longer applies. Instead, [StarReplies](StarReplies.lean) proves that all **eighteen** placements moving the center of a star have nonzero score. This contradicts small support. [CharThree](CharThree.lean) gives the two sharp thresholds for arbitrary fields of characteristic three and [RankFourFC](RankFourFC.lean) proves the equivalent explicit move-order statement.

For the upper bound, identical coordinate bases with identity first order force a derangement. A repeated vector in a column persists until its determinant vanishes. This is an actual obstruction to winning, proved for arbitrary rank in [SecondCeiling](SecondCeiling.lean). In rank four all nine derangements win on this input over every characteristic-three field, by [RepeatedFour](RepeatedFour.lean).

## Scope and prior work

* **Earlier numerical result.** [Svyable/500 #60](https://github.com/Svyable/500/pull/60) already obtained the sharp ordinary-game answer over the three-element field. [Section 4](https://github.com/Svyable/500/blob/69689b25f1cb3da6908b66f23b87c644c842444e/novel/frontier-wall-bridges-2026-12-13/REPORT.md) and the [C++ audit](https://github.com/Svyable/500/blob/69689b25f1cb3da6908b66f23b87c644c842444e/novel/frontier-wall-bridges-2026-12-13/rota4.cpp) enumerate 63,180 projective bases, of which 9,449 have exactly nine nonzero scores. A fresh replay reproduced the histogram. The contribution here is a structural Lean proof using two-image coverage and exchange that also permits an adaptive third-round ban. The proof never enumerates the projective bases.
* The original [Formal Conjectures statement](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/Wikipedia/RotaBasisConjecture.lean) asks for offline existence. The numerical online guarantee here is a separate quantitative variant restricted to the stated dimensions and fields.
* [Bollen and Draisma, Theorem 2.2](https://arxiv.org/abs/1312.5953) give an online existence criterion via the signed Latin-square count. Their discussion of repeated standard bases is relevant to the upper bound. The new question counts distinct second replies that work against arbitrary future bases and bans.
* Eren Ercan's [prime-rank and next-prime results](https://arxiv.org/abs/2612.11136) and [linear saturation work](https://arxiv.org/abs/2612.11180) address prescribed assignments, incidence graphs and repeated placements. I found no matching second-reply threshold in these sources. This is a targeted comparison, with no priority claim.
* This AI-assisted work extends the repository's [two-mark theorem](https://github.com/Svyable/500/pull/125), [adaptive exchange proof](https://github.com/Svyable/500/pull/141) and [ring transfer](https://github.com/Svyable/500/pull/143). It leaves the exact minimum in ranks at least six and the unrestricted Rota conjecture open.
* [FourProject](FourProject.lean) proves the nine-or-star reduction over arbitrary characteristic-three fields. [FourIdentity](FourIdentity.lean) proves the key polynomial identity. The [extension-field proof](FourSharp.md) is now certified in Lean. The proposed [asymptotic improvement](RigidGrowth.md) remains a written argument.

Run `bash check.sh` from this directory. The executable checks include the Lean axiom lists, kernel replay and the independent rank-four arithmetic audit. The Python results are supplementary and are never used as Lean premises.
