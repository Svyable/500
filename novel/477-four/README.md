# Atlas 477 · How long must weight cycles be?

Orient a gracefully labeled tree with n edges toward label zero. For each
positive label x, let u(x) be its parent and w(x) = |x − u(x)|. The weights
permute 1 through n. All cycles counted below are cycles **of w**.

* **Four.sharp**. The largest path admitting only cycles of length at most
  three has **17 edges**. One labeling in path order is
  5, 12, 9, 7, 13, 1, 15, 6, 11, 10, 2, 17, 0, 16, 3, 14, 4, 8.
* **Four.many**. If B positive labels belong to cycles of length at least
  four on a path, then n ≤ 27 + 18B.
* **Four.frequency**. For every gracefully labeled tree, let L count
  positive labels with no children and R count positive labels returning
  within k steps. For all integers k ≥ 0 and m ≥ 1,

      2 m² (R − 3m·2^(k+1)) + n² ≤ 3n + L n².

* **Four.half**. On every path with n ≥ 576·4^(k+1), at least half of
  the positive labels have period greater than k. This rules out any
  uniform bound on cycle lengths in a construction for all trees.
* **Four.matching**. On 2^k edges the classical zigzag labeling has every
  period dividing k+1. Thus logarithmic order suffices on this sequence.
  The constants in the bounds need not be optimal.

[Model.lean](Model.lean) uses label coordinates. A strict rank forces every
parent trajectory to reach zero. Conversely distance from zero supplies
the rank. A path has at most two children at zero and at most one
elsewhere, exactly the conditions in Chain. Zero may be internal.
This interpretation is written here. The new Lean proofs start with
parent maps. [Earlier graph work](../477-cycles/README.md) covers involutions.

## Why long cycles are inevitable

Put E(x) = (x + u(x) − n)² and M(x) = x(n − x). Summing squares of
weights gives

    2 Σ E(x) + n(n−1) = 4 Σ (M(x) − M(u(x))) ≤ L n².

Only missing parents can contribute positively. Hence w approximates
the folded doubling map |2x − n| in mean square when L is small.

Record the signs of x − u(x) along a returning orbit, with a leading
bit for its length. Define D₀ = 0 and
Dⱼ₊₁(x) = ceil((E(x) + Dⱼ(w(x)))/2).
Since w permutes the labels, Σ Dₖ ≤ Σ E + n. Two labels with the
same first sign satisfy

    2(x−y)² ≤ (w(x)−w(y))² + 2E(x) + 2E(y).

Iterating to the common return shows that equal codes and both Dₖ < m²
force |x−y| < 3m. Adding the residue modulo 3m therefore identifies
each such label uniquely. There are fewer than 2^(k+1) codes, and
every remaining return costs at least m². This proves the bound.
For the converse example use the path 0,n,1,n−1,2,… . In coordinates
j = n−x the weight map doubles modulo 2n−1 up to sign. When n = 2^k,
multiplying by 2^(k+1) returns the same representative up to sign.

## The sharp cutoff

[Prices.lean](Prices.lean) assigns a price to each label and a budget
to each parent. On each singleton, pair or triple the total price is
covered by the parent budgets. Paying separately for zero's children
and long cycles gives the bound in Four.many.
[Certificate.lean](Certificate.lean) verifies integer prices for the
remaining sizes. No optimizer is trusted. At 18, the tables force
either 4 → 15 → 2 → 16 → 4 or 4 → 16 → 5 → 13 → 4 in the **parent**
map. Strict rank excludes both. [Witness.lean](Witness.lean) checks
the attaining path.

## Scope and replay

Four.Conjecture quantifies over every parent-first input tree, including
n = 0, and asks for a bijection of its original vertices realizing all
weights. It remains open here. The bounds constrain existing labelings.
They do not construct one on an arbitrary prescribed tree. A scoped
search for graceful permutations, weight cycles and graceful tree
labelings found no direct precedent for these particular bounds.
Priority is unconfirmed. The zigzag construction itself is classical.

Run `bash novel/477-four/check.sh` with Lean 4.36.0. The script builds
with fatal warnings, replays each module, audits six declarations and
compares the four main statements to a separate template importing only
Model. Only the generated challenge uses holes. The two negative tests
change one parent and inflate one certificate budget.
