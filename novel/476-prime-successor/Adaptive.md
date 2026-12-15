# Adaptive vetoes in online Rota

Let $p$ be an odd prime, $n=p+1$ and $K$ any field of characteristic $p$. In round $k$ the opponent sees the previous placements and chooses a fresh row index, its ordered basis of $K^n$ and a set of forbidden permutations. The player chooses an allowed permutation irrevocably. The goal is to end with every column a basis.

**Theorem.** The player wins if in each round the opponent forbids strictly fewer than

$$
Q_k(n)=\prod_{j=1}^n\left\lceil\frac{j}{k}\right\rceil
=(q!)^k(q+1)^r,\qquad n=kq+r,\quad 0\le r<k.
$$

The guarantees hold together. The first placement can be prescribed arbitrarily. For round two one can replace $Q_2(2m)=(m!)^2$ by **nine** if $m=2$ and by

$$
(2m^2+2m-2)((m-1)!)^2
$$

if $m\ge3$, keeping all later quotas. In rank four, nine is sharp over every field of characteristic three. The ring schedule below uses the same threshold via the residue field. The table gives lower bounds on the number of safe moves before bans.

| Dimension | [Previous second-round bound](Swap.md) | Improved round 2 | Round 3 | Round 4 |
|---:|---:|---:|---:|---:|
| 4 | 6 | 9 | 2 | 1 |
| 6 | 15 | 88 | 8 | 4 |
| 8 | 28 | 1,368 | 72 | 16 |
| 12 | 66 | 1,180,800 | 13,824 | 1,296 |

For example, in dimension six with the first row fixed, the opponent can ban 87, 7, 3, 1 and 0 permutations in the five remaining rounds. In general the last quota is one, consistent with the [last-round obstruction](LastRound.md).

## Formal statements

* [SecondGain.lean](SecondGain.lean) proves the strengthened count for both games. [CharThree.lean](CharThree.lean) proves sharpness in rank four over all characteristic-three fields. See [the proof outline and comparison](SecondGain.md).
* [Adaptive.lean](Adaptive.lean) defines the game in Branching.Resilient. Its terminal condition checks every column determinant, and Branching.play propagates the quotas from a nonzero signed prefix over any field.
* [Online.lean](Online.lean) proves Branching.after_first for an arbitrary prescribed first placement and Branching.all_rounds from the empty board.
* [Enhanced.lean](Enhanced.lean) proves Branching.enhanced_second and Branching.enhanced_four. Both give earlier guarantees with Resilient on the remaining rounds. The second basis is arbitrary and the first permutation is an explicit argument.
* [CountFormula.lean](CountFormula.lean) proves the closed form for the recursive quota.

## The local argument

After $k-1$ rows, suppose one permutation of the next row has nonzero signed completion score. Hold its labels fixed while varying the vectors assigned to its slots. The resulting function is additive in each slot. Relabeling the chosen vectors preserves nonvanishing by the determinant transfer identity. See [Layer](Layer.lean) and [Fibers](Fibers.lean).

Take more than $k$ slots. If all contain the same nonzero vector $x$, choose each future basis to contain $x$. The change of basis scales the score by a nonzero factor. Each surviving summand needs $n-k$ further copies of $x$ in distinct columns outside the chosen slots, where fewer than $n-k$ columns remain. The zero vector is immediate. See [Vanish](Vanish.lean).

Polarize on these slots by substituting subset sums of their original vectors. Partition assignments by their exact label images. Induction over subsets shows each exact-image sum vanishes. In the full-image sum the assignments are precisely the rearrangements, so the original nonzero term forces another. This uses no division in the field. See [Polar](Polar.lean) and Branching.local_swap.

Fix one reference permutation. If each of $s$ free slots sees at most $d$ labels, pick a slot and delete the slots whose reference labels occur there. Repeat on the remainder. If $s>kd$, one can pick $k+1$ slots. No picked slot can take the reference label of a later one, making the reference permutation unique among rearrangements on those slots. This contradicts local exchange. Hence some slot has at least $\lceil s/k\rceil$ possible labels. Partition by that slot and induct on the rest, obtaining $Q_k(s)$. See [Count](Count.lean).

The opening uses [choose_second](EveryOdd.lean), so it needs no nonzero empty-board score. Thereafter [ready.step](../476-three-marks/Freeze.lean) gives a seed for each new basis. At every step the supported family is large enough to survive the veto.

## The stronger second round

After normalizing the first basis write $D_{xi}=B_{xi}(B^{-1})_{ix}$ for the second matrix $B$. The rows and columns of $D$ sum to one. For distinct slots $i,j$ and labels $x,y$, the [two-slot calculation](TwoImages.lean) ensures a supported permutation with $r(i)=x,r(j)=y$ whenever $D_{xj}+D_{yi}\ne0$. Each nonempty part with two images prescribed contributes at least $((m-1)!)^2$ by the local argument.

The earlier count for $m\ge3$ gives $(2m-1)(m+1)((m-1)!)^2$. Suppose a row $x$ has a value $u$ with multiplicity $h<m$. Partition by the position $i$ of $x$. Whenever a copy of $u$ remains outside $i$, either a slot with that value accepts all $p$ other labels, or a label $y\ne x$ with $D_{yi}=-u$ can occupy every remaining slot whose value differs from $u$. For $h\ge2$ this gives at least $n(p-h)+h$ disjoint parts. For $h=1$ omit the unique occurrence to get $p(p-1)$. Both meet this earlier bound after multiplication by the common contribution.

The same reasoning applies to a column by inversion. Otherwise every row and column is constant 1 or has two values each repeated $m$ times summing to 2. Removing one entry preserves these palettes. No row palette equals the negative of a column palette in odd characteristic, giving all $p$ choices of a second image or preimage for each $i$. [MarkedBound.lean](MarkedBound.lean) proves the same bound using row frequencies alone. [The additional gain](SecondGain.md) uses two distinct large fibers in the balanced case and an exchange inside a forced square in the unbalanced case.

This AI-assisted development extends [the three-position argument](https://github.com/Svyable/500/blob/717d8b3691287e36be6245f1b508b8908c2b43d3/novel/476-prime-successor/Factorial.md) and [the intercalate identity](https://github.com/Svyable/500/pull/125). The online formulation and alternating method build on [Bollen and Draisma](https://arxiv.org/abs/1312.5953). No optimality, general matroid, priority or registry claim is made.

## Adaptive vetoes over rings

Let $R$ be a nontrivial commutative ring and suppose the odd prime $p$ is a nonunit in $R$. Use $n=p+1$ rows, with bases represented by matrices of unit determinant. The [ring theorem](RingAdaptive.lean) gives the following equivalence.

$$
\text{The player wins with the above quotas, including the improved second round}
\iff R \text{ is local.}
$$

In dimension six this permits the opponent to forbid up to **719, 87, 7, 3, 1, 0** permutations on successive rounds. For example, it applies over the integers modulo $5^a$ for every $a\ge1$. Over a product of two nonzero fields of characteristic five even the game without vetoes fails.

The general reduction works for every schedule. An onto ring homomorphism to a field that detects units preserves the game in **both directions at every position**. Lift the next basis entrywise or reduce it, carry over the identical forbidden set, and keep the same reply. At the terminal position, the determinants detect the required bases. This proves `veto_game_map`. In particular the residue field controls the game over any local ring.

In rank at least two, any winning schedule with positive thresholds implies an ordinary win by allowing the empty forbidden set every time. The [offline obstruction](RingRota.lean) then forces locality. Conversely, when $R$ is local and $p$ is a nonunit, its residue field has characteristic $p$. The field strategy therefore lifts to $R$. The equivalence is exact for the stated schedule. Whether larger thresholds are possible is a separate question.

The four audited declarations are `PrimeRota.Rings.veto_game_map`, `veto_iff`, `field_profile` and `prime_veto_iff` in the same namespace.
