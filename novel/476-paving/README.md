# Rota’s basis conjecture for paving matroids

This is a Lean formalization of **Geelen and Humphries, Theorem 1.1** in [Rota’s Basis Conjecture for Paving Matroids](https://www.math.uwaterloo.ca/~jfgeelen/Publications/paving.pdf) ([journal version](https://doi.org/10.1137/060655596)). The proof follows their exchange and induction strategy, with a separately derived propositional proof at rank three.

## Simultaneous forbidden lists

[Lists.lean](Lists.lean) strengthens the conclusion under the same hypotheses. The original exchange and induction method is due to Geelen and Humphries. We make no claim of priority for the refinement.

Number rows and columns from zero. For every cell (i,j) strictly below the diagonal, independently forbid up to max(0,n−j−3) elements of input row i. Leave all other cells unrestricted. **Paving.list_rota** produces one layout obeying all the lists simultaneously, with each column a basis of its own matroid. The lists are fixed in advance.

For rank six there are five eligible cells in column zero with three bans each, four in column one with two each and three in column two with one each. That gives 26 simultaneous forbidden assignments.

**Paving.separated_layouts** produces n−2 layouts. In each cell below the diagonal in column j, the first max(0,n−j−2) layouts use pairwise distinct elements. In particular the first columns of any two layouts agree in at most one row. The layouts are labelled, and the conclusion allows other columns to coincide.

The key observation is that the trade only needs three eligible elements on the incoming side. Process the least remaining index as pivot. At column j there are n−j unused elements per active row, so even after all bans at least three remain eligible. The removed pivot row has no restrictions in later columns. The original rank-three result finishes the unrestricted tail. To construct layout t starting at zero, forbid all earlier choices in each eligible cell with t+j+3 ≤ n.

## Exact statement

In [RotaPaving.lean](RotaPaving.lean), `Paving.geelen_humphries` allows n different matroids, n ≥ 3. Each input row Bᵢ is an n-element basis of Mᵢ, the rows are disjoint, and their union lies in every ground set. In each Mᵢ every ground subset of size less than n is independent. This is the paving condition at rank n. The input bases already determine the rank.

The output assigns a bijection from the n column labels to each Bᵢ. For each j the set of entries in column j is a basis of Mⱼ. In particular the columns are disjoint, each meets each row exactly once, and every input element is used. The theorem also accommodates ambient types with unused elements.

`Paving.rota_paving` takes a single Mathlib matroid on labelled occurrences and returns row permutations. `Paving.rota_six` specializes this to the same six-by-six model used in [the local repair result](../476-rota-six/). All ranks in this proof require paving. The general conjecture for arbitrary matroids remains open here. This result makes no claim on the separate characteristic-five argument.

## Proof structure

1. [Exchange](Exchange.lean) derives a deletion rule from Mathlib independence augmentation. Given a basis, a fresh element and two possible removals, one removal works. A pigeonhole argument allows an exchange between two bases even when they are bases of different matroids.
2. [Induction](Induction.lean) processes the other rows one at a time, exchanging an unused element of the pivot row for an element of each. The finished pivot row becomes the first transversal. Each exchanged element of the original pivot row is reserved for the corresponding remaining column. The resulting predicates still satisfy the deletion rule. This avoids rebuilding the contracted matroids and the reconstruction proves every row injection explicitly.
3. [Triples](Triples.lean) derives the rank-three rules by exchange. Each target matroid must accept at least one label of its own row for any two fixed entries of the other rows. Rejected triples sharing two entries imply further rejections, encoded by the rectangle and crossing rules.
4. [Rules](Rules.lean) describes 81 propositions, one per target and possible transversal. A counterexample would block all 216 choices of three row permutations. [prove.py](prove.py) searches for a contradiction and emits an ordinary Lean proof term. Its only logical inputs are the explicit rules and the blocked layouts. Lean checks every clause application and branch. The Python search result alone supplies no evidence to the theorem.
5. [Three](Three.lean) transports the finite result back to sets of arbitrary elements. [RotaPaving](RotaPaving.lean) closes the induction, derives the multi-matroid statement, and extracts the permutations.

## Reproduction

Run `bash novel/476-paving/check.sh` from the repository root with elan and Python 3 installed. The script uses Lean 4.36.0 and pins Mathlib to the commit in [lakefile.toml](lakefile.toml). It generates the rank-three term in a temporary directory, builds the eight modules with warnings as errors, checks the printed dependencies of nine named theorems, and replays the proof. The only permitted axioms are `propext`, `Classical.choice`, and `Quot.sound`.

The CI workflow checks out the explicit PR head SHA. This is a formalization of a known class theorem. It leaves the Atlas kill ledger unchanged.
