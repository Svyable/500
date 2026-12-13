# Online Rota with no lookahead

Let $p$ be an odd prime and $K$ any field of characteristic $p$. In dimension
$p+1$, each basis can be placed **at the moment it arrives**. The opponent
chooses the next unused row and an arbitrary invertible matrix after observing
all earlier placements. The player replies with a permutation of that row.
After all $p+1$ rounds each column is a basis.

[EveryOdd.lean](EveryOdd.lean) proves the following theorem. Here
`[Fact p.Prime]` is in scope and `D` abbreviates `Option (ZMod p)`.

```lean
theorem no_lookahead (K : Type*) [Field K] [CharP K p] (h : 2 < p) :
    Wins (p+1) ∅ (fun _ => (1 : Matrix D D K)) (fun _ => 1)
```

The starting set is empty. The two constant functions initialize the board.
[Wins](Strategy.lean) overwrites both entries when the corresponding row
arrives. Its successor case places the existential choice of the permutation
before the universal quantifier over the next opposing move. Its base case
requires a full board and a nonzero determinant in every column. The theorem
gives existence of a strategy, with no efficiency bound.

## Why the second move suffices

The player leaves the first basis in its given order. Change coordinates
so that this basis becomes the identity. Denote the second basis matrix
by $B$ and its inverse by $Y$. The target in [Opening](Opening.lean) is
a permutation of $B$ for which the signed sum of completions is nonzero.
The existing [freezing proof](../476-three-marks/Freeze.lean) can then
place every later basis one at a time. No later basis enters this test.

Suppose all second moves fail it. Lock the first row and test the second
with one, two or three rank-one label projectors. Each masked sum must
also vanish, since every surviving choice freezes to an allowed move.

### One and two positions

Use signed Latin-square counts with the first row fixed in standard
order. Let $M$ count the second row sending $i$ to $j$, where $i\ne j$.
Write $W(r,s)$ for the count sending $(i,j)$ to $(r,s)$, and $A=W(j,i)$.
[TwoCounts](TwoCounts.lean) proves $((p-1)!) M=d$ over the integers,
where $d$ is the nonvanishing scalar from the [basis proof](README.md).
The one-position test forces $B_{x i}Y_{i x}=1$ for all $x,i$.

The two-position test in [TwoMoment](TwoMoment.lean) has twice its value
equal to

$$
2A-c+c\bigl(G(i,j)-G(j,i)\bigr),\qquad c=A-2M,
$$

where $G$ is the ordered two-column minor from the two projectors.
Reversing the labels exchanges the two $G$ values. Vanishing in both
orders forces $c\ne 0$ and the two values equal. Thus all ratios
$B_{x r}Y_{r y} B_{y i}Y_{i x}$ are signs. [Binary](Binary.lean) already
rules this out unless $4$ divides $p+1$.

### Three positions

For $p\ge5$, choose three distinct labels and normalize their three
pairwise ratios at a common column $i$. Two of the sign functions have
sum zero, as does their product. Each of the four sign patterns occurs,
by summing the corresponding product of two sign indicators. Choose
columns $i,j,k$ with patterns $(+,+),(+,-),(-,+)$.

[TripleSlots](TripleSlots.lean) derives the three-column determinant
expansion. [Classes](Classes.lean) classifies the signed Latin counts
under conjugation of the indices. Group the outputs by $i,j,k$ and their
complement. For distinct outside labels $x,y,z$, denote the counts for
second-row images of $(i,j,k)$ by the following letters.

| Images | Count |
|---|---|
| $(x,y,z)$ | $O$ |
| $(k,x,y)$ | $U$ |
| $(k,x,i)$ | $T$ |
| $(k,x,j)$ | $P$ |
| $(j,k,i)$ | $C$ |

The all-outside coefficient cancels. Three orders of the same marked
labels give the following [checked evaluations](Evaluate.lean).

$$
E_1=18U-12T-12P+8C,\quad E_2=6U-16P+8C,\quad E_3=6P-6T.
$$

The key identity is $3(E_2-E_1)+4E_3=12(T+P-3U)$.
All three values vanish by hypothesis. Yet $T+P-3U=W(k,x)$ in the
field, and $2W(k,x)=c\ne0$. [Conflict](Conflict.lean) proves both
sides of this contradiction.

### Characteristic three

The coefficient 12 vanishes. [OrderFour](OrderFour.lean) exhibits all
six squares for the two-position count on four distinct indices and
proves exhaustiveness and sign $+1$ for each. [MoveFour](MoveFour.lean)
transports the count to the required row indices. It is six over the
integers, hence zero in the field, again contradicting $2W(k,x)\ne0$.

## Scope and replay

Run `bash novel/476-prime-successor/check.sh` from the repository root.
The proof uses the same signed determinant framework as [PR #31](https://github.com/Svyable/500/pull/31).
For the classical online formulation see
[Bollen and Draisma](https://arxiv.org/abs/1312.5953).
The online result here concerns odd prime characteristic and dimension
one larger than that characteristic. The separate offline result includes
characteristic two. No claim of mathematical priority is made.
