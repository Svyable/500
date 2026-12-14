# Three parallel planes in any direction

**Computational theorem.** Let C be trifferent in F₃¹¹ and contain three complete parallel affine planes of dimension two. Then |C| ≤ 36. If |C| > 27, the direction has multiplicities (4,3,2,2) with no constant coordinates, and C lies in a unique 36-word completion. All extremizers in this restricted problem are equivalent under coordinate permutations and symbol permutations. This extends Rigidity.md from a fixed direction to all directions.

In particular, 36 is sharp among codes invariant under translations by a two-dimensional subspace. Every 37-word candidate must avoid three full parallel planes in **every** direction, even when its other ten words have no symmetry. No global upper bound of 36 follows.

## Two Lean theorems for arbitrary coordinate sets

* Saturation.lean proves that for a valid direction H and a trifferent set B stable under addition by H, if v separates every pair of B, then adjoining v−H preserves trifference. For a triple with one new point, translate that point to v. For two new points and an old point z, reflect by w ↦ v+z−w. This sends z to v and the other two points into B. Three new points reduce to H by reflection. The proof needs neither a dimension bound nor a finite ambient space.
* Directions.lean proves that the columns of an injectively parametrized trifferent plane meet every projective direction. For instance, the parameter triple (0,0),(1,1),(2,1) forces a column (m,n) with m nonzero and n zero. Three other triples force the remaining slopes.

## Reduction and exact checks

Translate one plane to H. Choose a basis. Each coordinate now has a linear form on the two parameters. Column sign changes normalize each nonzero form to a, b, a+b or a−b. A basis change realizes every permutation of these four projective points. Indeed GL(2,3) has 8·6 elements and the kernel on the projective line consists of the two scalar matrices (fix two independent lines and their sum). Sort the positive multiplicities and retain any zero columns. The 38 possibilities are exactly the rows of directions.txt.

Represent each coset by its unique word zero on the first a and first b positions. A representative fits a seed if it separates every pair in the seed. When the seed is a union of full cosets, saturation shows that the entire coset fits. Normalize the second plane under translation of its representative within its class, overall sign and permutations of identical columns. Enumerate every third coset passing the pair conditions against the first two. Test every remaining coset for fit against all three.

The two checkers agree on 393 second-plane types and 32,349 indexed third choices. All but 56 choices have empty pools. Each exception admits exactly one additional coset, and all occur in the (4,3,2,2) row. These are counts after normalizing the second plane only. They are not labeled counts or full orbit counts. The previously checked fixed-direction classification in Rigidity.md then gives uniqueness up to isometry. Its coordinate order differs by a permutation.

## Reproduction

Use core Lean 4.36.0, GNU C++17 and Python 3.11 or newer, with assertions enabled.

    export LEAN_PATH=.
    lean -DwarningAsError=true -o Saturation.olean Saturation.lean
    lean -DwarningAsError=true Directions.lean
    g++ -O3 -std=c++17 directions.cpp -o directions
    ./directions > actual.txt
    diff directions.txt actual.txt
    python3 directions.py

The C++ program uses three coordinate masks per word. Python independently intersects digit stripes over the 19,683 quotient representatives, chooses a different ordering of first representatives and checks every triple in every surviving completion directly. The table records multiplicities plus constant columns, eligible second cosets, second types, indexed third choices, then remaining coset count = frequency. The two general lemmas and the prior fixed-direction representative certificates passed Lean. The direction normalization, enumeration and assembly into the global restricted theorem are written and computational.
