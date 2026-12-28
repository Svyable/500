# Selected-pair information charge

Mathematical inspiration: C. M. Hong, [Erdős Problem 67: A Short, Lean-Verified Proof by Dilation and Entropy](https://hexagonmath.org/2612.08112v1), Dec. 26 2026, §§2–4 (particularly Lemma 3), [PDF](https://hexagonmath.org/pdf/2612.08112v1), CC BY 4.0; the source cites Tao and Tao–Teräväinen's entropy decrement. We independently read the published argument, not independently replayed the author's Lean archive. This is original downstream code, not donor code or a novelty claim.

Reuse: [Svyable/matheconlib exact ea384b47](https://github.com/Svyable/matheconlib/blob/ea384b47d3ca209fa178f46913783f6f77bd81ba/MathEconLib/Probability/FinDist/Pinsker.lean) supplies the existing native FinDist support-safe KL and sharp Pinsker span certificate. Its companion native compProd and map are used directly; no second distribution, KL or Pinsker definition. Mathlib/Lean 4.36 are the same pinned versions as that dependency. This is isolated to this standalone package, not a new dependency of all Proof Atlas or an upstream MEL proposal.

## The finite certificate

Given the genuine joint law P of a finite block and a selector, let Q be the product of its marginals and I=KL(P‖Q). Joint support is automatically contained in Q's support. If the two bounded selected coordinates each have absolute value at most B, then
`(E_P F−E_Q F)^2 ≤ 2 B^4 I`,
for their product F. If every fixed selector under the block marginal has the same correlation, E_Q F is exactly that common correlation. A supplied joint correlation identity then gives the two-point charge at a single selected pair.

For disjoint actual dyadic bands of finite labels p, assume the stage information sum is at most
`2(h+1)·2^k·(b_k−b_{k+1})`.
The finite sum of gap(p)^2/p through stage K is bounded by
`4 B^4(h+1)(b_0−b_K)`.
The reciprocal mass of labels whose gap is at least epsilon is charged at epsilon², with the same upper bound. This keeps the final entropy rebate rather than discarding it. The combined theorem consumes actual finite joint laws and the displayed stage hypothesis.

Boundary control: a fair sign coupled perfectly to its selector has expected pair product 1 under the joint law and 0 under the independent law; marginal agreement alone does not justify independence. The input stage entropy inequality is **not** automatically inferred from an arithmetic shell.

## Attack recipe: entropy charge of one selected pair

1. Identify an actual probability model and uniformly bounded observable of **one** pair chosen by a residue/selector; don't pay the entire block in its span.
2. Prove the fixed-selector correlation identity from stationarity, or state the precise available substitute. Prove the joint selected correlation from conditional scaling/transport. Neither is free for a greedy root.
3. Use the exact native support-safe KL against the product of marginals. Distinct selectors may share a block, so the sum of their informations needs a real entropy chain rule with independent residues and the actual conditioning variables. Don't sum correlated budgets.
4. Prove the shell entropy-drop premise from conditional entropy, block subdivision, and shift-compatible conditioning. The Lean theorem composes that premise; it does not assert it for arbitrary blocks.
5. Apply the finite telescope on disjoint dyadic label bands. To pass to infinite primes require separate summability/limit justification. No pointwise #460 divergence, arbitrary greedy process stationarity, Hilbert scalar-process construction, spectral theorem or full Erdős 67 proof is claimed. The paper's large-length mean-square is an iterated limit, not a uniform finite-prefix rate.

Run `lake update`, `lake exe cache get`, `lake build SelectedPairEntropy`. Exact CI separately checks warning-fatal source, named standard-only axioms and fresh independent kernel replay.
