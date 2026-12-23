# Nine-pile exact integer game: verified threshold bracket
This isolated research branch extends `palomar/integer-piles` at 0a7a3f3 without changing its challenge, solution or comparator. `TwoSided.lean` reuses the proof from Svyable/500 research/coin-two-sided-deficits at fe6709a, checked against the pinned 4.35.0 dependencies here.

For nine nonnegative integer piles and weakly monotone subsequences, the exact predicted cap is `3B + 3 + ceil(sqrt r)`, where N=9B+r, 0<=r<9.
* `NinePiles.predicted65_false`: the formula fails at N=65. The witness has cap at most 25, while the predicted cap is 26.
* `NinePiles.threshold_necessary`: any uniform block threshold is at least B=8.
* `NinePiles.exact52` and `exact_from468`: the two-sided deficit proof.
* **`NinePiles.exact37` and `exact_from333`**: full optimality and attainment for every B>=37, i.e. every N>=333. The new 4+3+2 pincer uses the five-object Erdős–Szekeres theorem on the complement of a monotone quadruple, then the area inequality; it is independent of the LP checker.
* `NinePiles.affine_dual`, `affine_propagate`, `rankChain_cap`, and `rankRatio`: soundness and budget transport for rank and positive-gap certificate families. These prove the implications given a valid covering certificate, not completeness of the finite search.

The standalone exact certificate checker independently supports B=8 computationally. **The full finite coverage theorem in Lean is not yet proved.** No claim of full resolution of the original real-valued Erdős #1026 is made. This is an exact integer refinement of the solved square-count case; classical weighted Erdős–Szekeres lower bound credited to Tidor–Wang–Yang, Wagner, and the square-packing method.
