# A counterexample to the pair LP for the Erdős Matching Conjecture

**Question 6.2 has a negative answer.** At rank 56 on 169 vertices a
rational feasible point for all four row types in Bence-Muk's Lemma 4.1
has objective strictly larger than the two-star. Lean checks the point,
the exact objective and a four-edge inequality separating it from
integral shifted families. The Erdős Matching Conjecture remains open.

## Sharp excess and rank descent

[Two equivalent formulations and rank descent](Excess.md) connects
the open sharp estimate to a forbidden-pair problem. Lean proves
that any counterexample above the base size yields a closed tail
violating the exact inequality while meeting both lower-rank
thresholds. A separate integer computation covers shifted
rules determined by seven vertices.

## Exact integral reduction

[The shadow inequality](Shadow.md) is equivalent in Lean to the
three-edge base case for all ranks at least two. A violation constructs
a counterexample with the same excess. The reduction also gives an exact
bipartite matching test for an arbitrary fixed tail.

## Beyond the original relaxation

[Two-sided results](TwoSides.md) gives the exact two-star upper bound when
deleting two vertices leaves an intersecting family. It also constructs
a fractional point passing every nonnegative four-coordinate inequality
and every clique inequality of the stated type. A directed triangle
inequality separates it at rank 12. The finite results are checked in
Lean. The final asymptotic extension is a separate written argument.

[Counting repeated rectangles](Charge.md) gives a global disjoint-pair
bound, forces all eight entries for the leading pair at rank at least
five in a shifted counterexample, and proves a limitation of all finite
weighted covers by directed-cycle cuts and individual upper bounds.

## The question and the answer

[ProofAtlas #339](https://www.proofatlas.ai/open-problems/) and
[Erdős #1020](https://www.erdosproblems.com/1020) concern the maximum
size of a uniform family avoiding a matching of specified size.
For three disjoint edges, [D.-A. Bence-Muk, arXiv:2612.17085v1](https://arxiv.org/pdf/2612.17085v1)
reduces the range above $3r$ to the base cases $n=3r+1$.
The paper gives Lean proofs through rank six and reports exact
certificates at rank seven in Remark 6.1. Question 6.2, also
[indexed as posed-5902](https://isitsolved.com/posed), asks whether
the resulting linear program always has value
$U(n,r)=\binom nr-\binom{n-2}r$.

Write $X$ for the sum of the coordinates of our point. In
[Gap.lean](Gap.lean), `rank56` proves $X>U(169,56)$ and
`not_tight` refutes the universal bound. The exact equality from
`exact_score` is

$$
3(X-U(169,56))=1125118151816655056557764597402977360461987.
$$

The excess is about 0.025145% of the two-star. This is a lower bound
on the LP optimum. We make no claim that 56 is the first failing rank.

## Why the pair constraints leave room

Number vertices from zero. Write $h_e(t)=|e\cap[0,t)|$. Choose any
integer boundary $b(t)\ge0$. All tests below use $1\le t\le n$.

1. Give $e$ one third if $3h_e(t)>t$ somewhere.
2. Give it an additional third if $h_e(t)\ge b(t)$ somewhere and
   $2b(t)+h_e(t)>t$ everywhere.

The second test implies the first at the crossing time.
The entire construction uses only three possible weights.

* **Shift (S).** Moving left increases prefix counts, preserving both
  tests. `rightOf_image` proves that coordinatewise comparison of
  increasing listings gives the prefix comparison used in Lean.
* **Threshold (T).** An edge to the right of $(2,5,8,\ldots,3r-1)$ has
  $3h_e(t)\le t$ everywhere, so it receives zero.
* **Matching (M).** Three weights sum to at most two even without
  disjointness.
* **Pair (P).** Suppose two disjoint left shifts of $e$ both avoid $c$.
  Counting their vertices in a prefix gives $2h_e(t)+h_c(t)\le t$.
  If $e$ earns the extra third, at its crossing we have
  $2b(t)+h_c(t)\le t$, so $c$ cannot earn the extra third.
  Thus $x_e+x_c\le1$. This covers every pair row, including all
  canonical pairs of Lemma 4.2.

The Lean statement imposes these constraints on *all* finite subsets.
Restricting its rational point to the rank-56 layer of the first 169
vertices gives the required LP vector. No relaxation to a few initial
coordinates or numerical optimization assumption enters the proof.

## Counting the objective

The boundary in `barrier` is a table indexed by prefix length.
We found it by varying the last time at each level near the curve
$(t+1.2\sqrt{2t(1-t/n)})/3$. The search has no role in verification.

For a Boolean test $A(t,k)$ let $D_A(t,k)$ count the $k$-sets in the
first $t$ positions passing every test so far. Starting from
$D_A(0,k)=[k=0]$, the last vertex gives

$$
D_A(t,k)=[A(t,k)]\big(D_A(t-1,k)+D_A(t-1,k-1)\big),
$$

with a zero second term for $k=0$. The theorem `count_correct` proves
this against the actual sum over the powerset layer. At $(n,r)$,
subtract paths with $3k\le t$ throughout from the full layer and add
the paths staying above $t-2b(t)$ minus those that also stay below
$b(t)$. This gives $3X$. Lean evaluates the equality by kernel
reduction. [replay.py](replay.py) independently tracks the three events
jointly with exact integers and checks small instances by direct enumeration.

| Weight | Number of edges |
|---|---:|
| 0 | 47211999063593313491457330283626978073665240 |
| 1/3 | 812094581695048052479727965909331538452789573 |
| 2/3 | 1831777365866177503041882529973779233672463867 |

## A valid inequality missing from the LP

[Cut.lean](Cut.lean) proves that any three edges with combined prefix
counts at most $t$ at every $t$ can be shifted to disjoint edges.
For $m$ total entries, some entry is at least $m-1$, or the prefix
of length $m-1$ is overfull. Remove that entry, pack the remaining
entries recursively and assign the removed one position $m-1$.

Consequently, if every triple among four rank-$r$ edges passes this
test, a shifted family with no three disjoint edges contains at most
two of the four. Theorem `separated` checks four explicit 56-sets,
each of weight $2/3$, and proves the inequality for every such
integral family. Their fractional sum is $8/3$. Adding this inequality
removes this point. Whether the strengthened relaxation is tight
remains unproved.

## Reproduction

Run `bash check.sh` in this directory with elan and Python 3.
Lean 4.36.0 and Mathlib fc4f59e577feb1a4956671bc04ac18aaaf8cd842
are pinned. The script builds fifteen modules with warnings as errors,
audits eighty-three declarations against the three standard axioms,
runs leanchecker on all fifteen modules and executes the Python replays.
The proof is self-contained over Mathlib. It reuses the published
LP specification and imports no external certificate or proof claims.

## Further consequence on paper

[A separate argument](Asymptotic.md) applies the same feasible-point
theorem on a fixed window of prefix lengths. It gives limiting LP density
2/3 against two-star density 5/9. The asymptotic argument has not been
checked in Lean.
