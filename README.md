# How badly can a regular resolution proof weight its clauses?

Sven Hardy Benson · 29 December 2026 · AI-assisted research and formalization

A regular proof asks each variable at most once along a branch. Even this consistency condition allows a logarithmically bad certificate in Kunisky's discrepancy program. The effect occurs on minimally unsatisfiable formulas with exactly one more clause than variables. The same formulas have good proofs in a different order.

## The result

Let $F$ be a finite CNF formula and $T$ a finite ordinary tree resolution refutation of it. Start at the empty clause and go to either premise with probability $1/2$ at each step. Write $p_C$ for the probability of ending at input $C$, adding up all its leaf occurrences. Put $w_C=|\operatorname{var}(C)|$, $D=\sum_C\sqrt{p_C}$ and

$$
J_F(T)=\frac{1+\sum_v\sqrt{\sum_{C\ni v}p_C}}{D}.
$$

Both polarities count in the inner sum. This is [Kunisky, §4.4, (38)–(41)](https://arxiv.org/pdf/2111.02974v1), after normalizing the square roots. Each occurrence at depth $d$ has probability $2^{-d}$. A variable can occur as a pivot in different branches. Regularity excludes a second query on any one branch. There is no restriction on repeated input clauses.

**Finite theorem.** For every integer $h\ge16$ set $N_h=128h^2 2^h$. Every regular refutation on at most $N_h$ variables satisfies $J\le 2h+16$. Some such refutation satisfies $J\ge 2h-1$, even with $F$ minimally unsatisfiable and of deficiency one. Both bounds are in the single Lean declaration [Fair.regular_resolution_envelope](Solution.lean). The universal assertion allows arbitrary finite indexing types, unused variables and repeated clauses. The example has distinct inputs. A formula with no refutation contributes nothing to the supremum.

**Consequence.** Let $R(n)$ be the supremum over regular refutations with at most $n$ variables. Then

$$
\boxed{R(n)=2\log_2 n-4\log_2\log_2 n+O(1).}
$$

Indeed, for $N_h\le n<N_{h+1}$, monotonicity gives $2h-1\le R(n)\le 2h+18$. Thus $\log_2 n=h+2\log_2 h+O(1)$ and $\log_2\log_2 n=\log_2 h+o(1)$. The same conclusion holds when the supremum is restricted to the minimal formulas above. The conversion from the finite inequalities to logarithms is on paper. Neither additive endpoint is claimed optimal.

## Short proof

**Upper bound.** A uniform truth assignment follows a unique branch by taking the premise whose pivot literal is false. A false resolvent leads to a false premise. In a regular tree this has the same law as independent fair choices. Hence $p_C\le 2^{-w_C}$, as observed in [Ercan, Theorem 5.1](https://hexagonmath.org/pdf/2612.05323v1). In Lean the same bound follows by induction. After a pivot has been used, any literal on it in a descendant input must survive up to the child. An input containing the pivot can therefore occur on at most one side.

Set $t=h+7$, $\delta=1/(t2^t)$, $a_C=\sqrt{p_C}$ and charge every incidence of $C$ the amount $c_C=p_C/(a_C+\delta)$. For a variable of load $r=\sqrt{\sum_{C\ni v}p_C}$, each incident $a_C\le r$. Thus $r^2\le(r+\delta)\sum_{C\ni v}c_C$, giving $r\le\delta+\sum_{C\ni v}c_C$.

The saving that matters is

$$ w_C c_C + t p_C\le(2t+1)a_C. $$

For $w_C\le t$ use $c_C,p_C\le a_C$. For $w_C>t$, the width cap gives $t a_C\le1$ since $t^2\le2^t$. Also $w_C a_C\le 2t(a_C+\delta)$. Only $w_C=2t+d$ with $d>0$ requires work, and there $d a_C\le 2^{-t}d\,2^{-d/2}\le2^{1-t}=2t\delta$. The elementary bound $d^2\le4\cdot2^d$ suffices.

Now $n\le t^2 2^t$, so $n\delta\le t$. The term $t\sum_C p_C=t$ pays for all the additive row errors. Summing gives $1+\sum_v r_v\le1+(2t+1)D$, and $D\ge1$ finishes the proof. In fact this estimate applies to any input law satisfying the width cap. By Ercan's assignment argument it also applies to consistent routing on arbitrary trees.

**Lower bound.** Use $k=2h$ columns in each of $m=20k2^h$ blocks. The variables are $y_i$ and $x_{ij}$ for $1\le i\le m$, $1\le j\le k$. The inputs are

$$ Y=\bigvee_i y_i,\qquad B_i=\bigvee_j x_{ij},\qquad E_{ij}=\neg y_i\lor\neg x_{ij}. $$

The outer clause selects at least one block, whose entries must all be false, contradicting $B_i$. Drop $Y$ and use all selectors false with a true entry in every block. Drop $B_i$ and select just $i$ with its block empty. Drop $E_{ij}$ and select just $i$ with only entry $j$ true in that block. In the last two cases give every other block a true entry. Thus every clause is needed. There are $m(k+1)\le N_h$ variables and $m(k+1)+1$ distinct clauses.

Query the blocks in order. In a block stop at the first true entry and record its index $j_i$. If the entire block is false, output $B_i$. If every block has a true entry, query the selectors until the first true $y_i$, outputting $E_{i,j_i}$, or output $Y$ when all are false.

This is exact ordinary resolution without weakening. At the end, resolve $Y$ with the selected binary clauses to obtain the disjunction of the recorded negative entries. Within a block, start with $B_i$ and eliminate its entries in reverse order. At each positive literal, the failure continuation supplies its negative together with the previously recorded negative entries. After the last elimination only the previous records remain. At the root these form the empty clause. No path repeats a pivot. This argument is the induction in the scan proof.

With $q=2^{-k}$, input $B_i$ has probability $(1-q)^{i-1}q\ge q/2$ because $2m\le2^k$. Input $E_{ij}$ has probability $(1-q)^{m-1}2^{-i-j}$. Hence

$$
D_B=\sum_i\sqrt{p_{B_i}}\ge \frac{m}{2\cdot 2^h}=10k,\qquad
\sum_{i,j}\sqrt{p_{E_{ij}}}\le\left(\sum_{i\ge1}2^{-i/2}\right)^2\le9.
$$

The remaining input contributes at most one. The $k$ private variables of every $B_i$ each contribute at least $\sqrt{p_{B_i}}$ to the numerator. Consequently $J\ge kD_B/(D_B+10)\ge k-1$. The Lean proof uses the corresponding inequalities directly, without a probability oracle.

**Why the order matters.** Querying selectors first and then only the selected block yields a read-once refutation. Resolve $B_i$ against its $k$ binary clauses to produce $\neg y_i$, then resolve all these units against $Y$. Kunisky's read-once estimate applies. In the opposite order the block tests have tiny total probability, yet their square roots dominate the denominator. Each such weight enters the numerator $k$ times. A sharp proof must account for both the number of variables and the repeated leaf labels.

## A small crossing of the proposed threshold

The independent [finite check](check.py) uses integer square roots to enclose the radicals in the exact fair laws. It also enumerates all assignments for five small block shapes, checks both routes and verifies clause-deletion witnesses. The numerical examples below are separate from the Lean proof.

| Blocks | Width | Order | Score (rounded) | Relative to $1+\sqrt{2}$ |
|---:|---:|---|---:|---|
| 12 | 3 | Blocks first | 2.377257 | Below |
| 13 | 3 | Blocks first | 2.430142 | Above |
| 13 | 3 | Selectors first | 1.701425 | Below |

The last two rows concern exactly the same 52 variables and 53 clauses. No global minimality of the example is asserted.

For a separate direct check, [enumerate.cpp](enumerate.cpp) constructs the two trees on the fly for each shape, checks pivot freshness, complementary premises, resolvent, empty root and deletion witnesses, and counts leaf probabilities in units of $2^{-n}$. For 13 blocks the blocks-first proof has 23,117,682 resolution steps. The selectors-first proof has 52. [verify_counts.py](verify_counts.py) compares the enumerated weights with the formulas above and encloses the scores using integer square roots. Neither program is imported by Lean.

## What this resolves

[Kunisky](https://doi.org/10.1137/22M149819X) established the read-once result and proposed the effective-depth certificate for general trees. [Yongxian Zhang](https://doi.org/10.5281/zenodo.24566237) and [Eren Ercan](https://doi.org/10.5281/zenodo.25476331) already showed that unrestricted fair proofs can have scores approaching the trivial upper bound $n+1$. Their concentration examples use repeated pivots. Ercan's Theorem 5.1 supplies the observation that repetition-free paths sample consistent truth assignments. The formula construction here is elementary. For the general theory of eliminating singular variables in minimal unsatisfiability, see [Kullmann and Zhao](https://arxiv.org/abs/1202.2600v5).

The proposed contribution is the two-term extremal law under regularity, with the lower bound already on a family admitting read-once proofs. The combination of the width cap, the incidence charge and the two geometric bounds is what gives a bounded additive gap. I found no earlier proof of this law in the sources checked. This is an AI-assisted self-review with no independent priority adjudication.

This is a statement about the quality of a particular dual certificate. It leaves open whether every minimally unsatisfiable formula has **some** good tree, as asked in [Ercan, Question 9.1](https://hexagonmath.org/pdf/2612.05323v1). It gives no increase in the Komlós lower bound, and assigns no solution status to any Erdős problem or the separate weighted two-sparse question.

## Reproduction

Use a clean checkout of this standalone snapshot with Git, Python 3, g++ with C++17, elan and the pinned toolchain. Run `bash ci.sh` from its root. The proof uses Lean 4.36.0 and [Mathlib v4.36.0](https://github.com/leanprover-community/mathlib4/tree/fc4f59e577feb1a4956671bc04ac18aaaf8cd842). The locked manifest pins the other dependencies.

- [Solution.lean](Solution.lean) states the finite result and joins the bounds proved in [Bounds.lean](Bounds.lean).
- [Challenge.lean](Challenge.lean) imports Mathlib alone. Its opening definitions and final statement are the audit surface. To avoid an admitted statement even in the Challenge, the intervening text includes a full copy of the supporting proofs. This explains its length and means these two files do not represent independent mathematical derivations.
- [Audit.lean](Audit.lean) checks the endpoint and the public mathematical steps. The script rejects any named report outside the standard trio `propext`, `Classical.choice`, `Quot.sound`. It checks the proof modules with warnings fatal and replays each module with `leanchecker` relative to imports.
- [comparator.json](comparator.json) selects only the endpoint. CI requests NanoDa and Con-Ron on the exported solution, then changes the Challenge by adding a redundant argument. The check must reject that altered statement even though it remains provable. The script restores the original statement and reruns the comparison.

The [research record](Sources.md) gives the versioned source comparison and ownership screen. No submission, registry acceptance or external mathematical review is implied by this package.
