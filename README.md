# How many sensitive bits can accompany a quadratic derivative?

[Catalogue 37a](https://teorth.github.io/optimizationproblems/constants/37a.html) tracks the degree–sensitivity exponent. Weighted composition searches need to decide which monomials through one input are compulsory. This note gives a sharp local constraint. It leaves the exponent and the unrestricted degree maxima unchanged.

Normalize a fully sensitive input to zero with output zero. Designate a bit b. Write the **loss** on a support S of the other bits as

    Q(S) = 1 + f(0,S) − f(1,S).

It lies between 0 and 2, vanishes on the empty support, and is at least one on singletons. On Boolean supports a quadratic loss has the form

    Q(S) = sum of aᵢ over S − sum of cᵢⱼ over unordered pairs in S.

Integer coefficients are automatic by evaluating singletons and pairs. The formal statements use this explicit expansion on every duplicate-free list. No degree bound is imposed on the part of f independent of b.

## Results

* **exactArity** proves that there are at most six other sensitive bits and exhibits seven sensitive bits in all. The example is NAE(b, NAE(first triple), NAE(second triple)), with NAE meaning “not all equal”.
* **rigidity** proves that in the six-bit case all aᵢ equal 1. The cᵢⱼ are zero or one, have row sums two and satisfy transitivity on distinct indices. Thus the edges of weight one are two disjoint triangles. This classifies the derivative, leaving freedom on inputs where the derivative vanishes.
* **noOneCubic** rules out even a quadratic plus one cubic monomial on seven other bits. In particular, on any eight-dimensional fully sensitive restriction of degree at most four, every bit belongs to at least two quartic monomials in normalized coordinates. This last translation uses the elementary fact that taking a first difference drops that bit from its monomials. The checked statement is directly in derivative coordinates.

For weighted searches, if every other bit costs at least w and the pivot costs more than D − 3w, a budget D permits only a quadratic derivative. The seven-bit bound then applies regardless of the monomials avoiding the pivot.

## Proof

On six vertices write A and C for the sums of singleton and pair coefficients. Sum Q ≤ 2 on the twenty triples to get 4C ≥ 10A − 40. Since C ≤ A and A ≥ 6, integrality gives A = 6. On any five vertices the ten triples give 3C₅ ≥ 10, so C₅ ≥ 4. Summing the six deletions forces C = 6 and every row sum equals two. Seven vertices are impossible because swapping the omitted neighbor makes all six entries in a row equal, and five equal integers cannot sum to two.

Every edge is nonnegative by the pair test. An edge of weight at least two would leave four nonneighbors at one end. All six edges among these four must be positive by the triple test, contrary to Q ≥ 0 on the four-set. In a binary row the three nonneighbors form a triangle, exhausting their degrees. The other three must form a second triangle.

Now allow a correction t supported on one triple. Deleting any of its vertices restores the six-vertex theorem. Comparing the row sums shows that the three internal edges have a common weight p ≤ 1. Each special vertex sends weight 2 − p outside. The full edge sum is 8 + p, by adding the missing row to a six-set. Hence t ≥ 1 + p. Summing Q ≤ 2 on the four extensions of the special triple gives 4t ≤ 9p − 2. Together they force 5p ≥ 6, impossible.


## Snapshot and replay

The [original development](https://github.com/Svyable/500/tree/6684c8f53e36f6622f917fe4b653724b8205326a/research/quadratic-pivot) includes an axiom audit and a negative test. This stand-alone snapshot uses Lean 4.36.0 with no external dependencies. Run `lake build` and `lake comparator` with Bubblewrap available. The compared statements are at the end of Challenge.lean. To keep both modules free of admissions, the Challenge includes the same proof argument under helper names. Comparator checks the statement match and the Solution proof. These are two presentations of one argument.

The snapshot is intended for review. It carries no claim of registry acceptance or priority. Codex developed the proof and Lean implementation at the request of the repository maintainer. See formalization.yaml for provenance.
