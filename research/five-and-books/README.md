# Five positions and one vertex deletion

Two independent finite results for problems in the [Bloom–Tao database](https://github.com/teorth/erdosproblems). Neither open problem is resolved. No priority claim.

## [Erdős 709](https://www.erdosproblems.com/709) and arithmetic Kakeya

For a finite family of integer progressions with pairwise distinct signed steps, let Rᵢ count distinct entries in position i starting from zero. Five.projections proves

    (number of progressions)⁴ ≤ R₀² R₁² R₂ R₃ R₄.

Pair progressions with the same start. Next pair these pairs when their ordered entries in position 1 agree. Two Cauchy inequalities bound the fourth power by R₀² R₁² times the number of resulting quadruples. For a quadruple with starts P,P,Q,Q and steps x,y,X,Y, record

    u = P + 2x,   v = P + 3y,   w = Q + 4X.

Because P+x = Q+X and P+y = Q+Y, we have 3Y = v − 2u + w. Recovering Y identifies the entire fourth progression by distinctness. This gives Q, then X from w, then the two first-position entries, and hence the first pair.

Five.kakeya specializes to a common finite set of naturals. Five.one_block takes the first five multiples strictly after the starting point for each divisor. Five.works_of_pow_le gives a distinct multiple for each of n distinct integers at least 2, maximum M, in every (start, start + 5kM] with natural start and n³ ≤ k⁷. This covers k = 0 vacuously. Hall applies because for each subfamily of size s, each of k disjoint blocks contributes at least s/k neighbors when k is positive.

[Prior proof](https://github.com/Svyable/500/pull/213) supplied the Cauchy counting and Hall code, following Star Fleet Math. The new recovery map reduces its 7k multiplier to 5k, preserving the exponent. Compare the [FC definitions](https://github.com/google-deepmind/formal-conjectures/blob/41fb62036c6ef73383f2ab65df0fb7d22b9bf81e/FormalConjectures/ErdosProblems/709.lean) and [Green and Ruzsa](https://arxiv.org/abs/1712.02108). The optimal order remains outside this proof.

## [Erdős 600](https://www.erdosproblems.com/600)

Use a symmetric loopless ordered edge set. Each edge lies in at least one and fewer than r triangles. Write m for its size, s for the number of ordered edges in exactly one triangle, and mᵥ for the size after deleting v and removing edges left without a triangle.

Books.survives proves that the cleaned graph remains admissible. A surviving triangle protects all three of its edges. Books.conservation proves

    ∑ᵥ mᵥ + 2m + s = nm.

Each edge is lost at either endpoint. Only an edge with one witness can also disappear when that witness is deleted. Books.forced_singles deduces s ≥ nm − nB − 2m from any upper bound B at order n−1. Divide ordered counts throughout by two for ordinary edges. This refines the [three-loss estimate](https://github.com/Svyable/500/pull/304). It leaves both [FC limits](https://github.com/google-deepmind/formal-conjectures/blob/41fb62036c6ef73383f2ab65df0fb7d22b9bf81e/FormalConjectures/ErdosProblems/600.lean) open.

## Replay

Use Lean 4.35.0 and mathlib 56a005855ea17e0b0958f73ec801ae140b0a1679. In a shell with the mathlib Lake environment and absolute LEAN_PATH entries, run `bash check.sh` here. The workflow checks the event head, warnings, theorem axioms, kernel replay and a mutation that duplicates position 3 in the reconstruction. A rejected proof mutation establishes dependence of this argument on the position. It does not rule out other four-position arguments.

Prepared with OpenAI Codex. Standalone research proofs with restated definitions. No publication or registry receipt.
