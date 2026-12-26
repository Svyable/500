# Full-hole matching by symmetry

This is a separate successor to the exact singleton-capacity obstruction in #519. For the same actual clique F on n−2 points, n=4r+1 and s=3, with three centres C inside the clique and r≥3, write U=clique vertex set minus C. Every missing star edge h has a disjoint escape e(h) in U. Permutations of U extend to actual ambient permutations fixing C and both omitted points individually.

For any collection A of escaping edges, apply every such permutation σ to the hole h and its chosen disjoint e(h). The mapped holes for which σ e(h) lies in A are all distinct and belong to the compatible neighborhood N(A). Averaging uniformly over permutations of U, using the existing TwoSpares.average theorem, gives the exact inequality

    |E| |N(A)| ≥ |A| |H|.

Because the star is strictly larger than the clique, the full missing-star capacity |H| is larger than |E|, and Hall gives an injection assigning a distinct disjoint missing star edge to every escape. The finite proof uses Mathlib's finite Hall theorem, not a new Hall formalization. The result holds on the actual two-omission clique for every rank ≥3. It does not prove Hall for arbitrary admissible EMC families, nor does it assert that the all-r matching minimizes use of multi-centre holes.

Method inspiration: Wu–Peng Brown–Erdős–Sós (10,8) two-phase closed-cluster matching, cited in the predecessor. No donor code copied. 
