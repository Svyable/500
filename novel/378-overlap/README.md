# Atlas 378 · Overlapping trifference constraints

**Conditional Lean reduction.** The numerical increase below follows from slack reported by Siddharth Bhandari and Abhishek Khetan in [Constructions and Upper Bounds for Trifferent Codes, v1](https://arxiv.org/html/2611.33212v1). Credit for the construction, the tilt, the wiring, the simultaneous alteration argument and the numerical certificates belongs to them. This does not establish a new construction, a priority claim or the exact rate.

## Why the last digits move

Write g = 1.162579 and G = 1.16257900393. Appendix A.3 of the paper reports uniform upper bounds of −10⁻⁵ and −10⁻⁸ on the pair and triple vertex exponents after adding (31/21) log g and (62/21) log g respectively. Use these guaranteed margins, ignoring the approximate extremal values. Lemma 2.12, its convexity argument and the profile count in its proof then give, at n = 124k, D = 84k,

* b₂ ≤ (84k+1)² exp(−124k log g − 84k/10⁵)
* b₃ ≤ (84k+1)⁶ exp(−248k log g − 84k/10⁸).

Here the b's are the expected counts divided by the corresponding power of the mean accepted size M, as in §2.5. The displayed Theorem 1.1 alone does not give these quantitative margins. The paper counts ordered configurations and can include diagonals. Distinct unordered edges cost no more.

Lean proves the two strict inequalities 124 log(G/g) < 84/10⁵ and 248 log(G/g) < 84/10⁸ via log x ≤ x−1, and checks G¹²⁴ ≤ 43589145600⁶ / 9⁵³. Thus R = Gⁿ ≤ M, R b₂ and R² b₃ both tend to zero, and eventually each is at most 1/4. Taking p = R/M leaves a trial with score at least R/2. Padding to all lengths loses only a fixed factor. This gives the written corollary T(n) ≥ Gⁿ/(2 G¹²³) for all sufficiently large n, using the paper's computations as external inputs.

## Formal scope

* Overlap.lean rounds fractional weights in a multilinear objective, removes a representative of every remaining edge, and averages over an arbitrary finite ensemble. Close pairs cover all triples having such a pair. Only far rainbow failures require triple edges. There is no independence assumption on the edges.
* Rate.lean proves the numerical comparisons, eventual decay, block result and padding. The theorem transfer assumes the explicit three ensemble bounds Counts. The conclusion Achievable refers to actual finite subsets of ternary words, with a positive uniform constant.

## What remains external

Construct the trial sample space by allocating 84k ports to 9k variables of degree two and 22k of degree three, uniformly over legal allocations. Use independent uniform permutations of nine symbols on each port. Retain an assignment when every 14-port group has multiplicities 4, 3 and seven singletons. Encoding each variable (x,y) by (x,y,x+y,x−y) over F₃ is injective and separates every triple of distinct symbols. Use distance below 3/8 of the variable count for the close relation. Every accepted assignment contributes one vertex. Each close pair of distinct vertices gives one pair edge and each far failure of three distinct vertices gives one triple edge.

Equation (9) gives the mean via 9^(31k) assignments, each accepted with probability (43589145600 / 9^14)^(6k). Multiplying the two bounds above by M² and M³ respectively and then by the sample-space size gives the remaining two inputs to Counts. The proof of these bounds for this particular ensemble, including the cover and its 45,670 retained-cell vertex comparisons, is external. No verifier for those cells is bundled here.

## Reproduction

Lean 4.33.1, mathlib 0df444a360eaa60ab8c11dca51a86af692955474, Lean4Lean f38a4509971938efcad3474120b64c9b54dcde88. With the mathlib build available, set LEAN4LEAN to the absolute path of the checker executable and run `lake env bash /absolute/path/to/check.sh` from that mathlib checkout. The replay trusts imported mathlib modules. Each new module is replayed separately.
