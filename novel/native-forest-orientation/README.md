# Native acyclic graph adapter for integer orientation

Uses the actual native Mathlib `SimpleGraph.IsAcyclic` of the undirected canonical support graph on ℤ (built with `SimpleGraph.fromRel`). The support may be disconnected. Restrict to the finite endpoint subtype, select a nontrivial connected component, and apply the existing native tree-leaf theorem. Transfer its unique adjacency to a unique canonical integer edge and remove it. Strong Finset induction yields the exact leaf-elimination certificate `PeelsTo ∅ S` required by #561. No replacement incidence or rounding proof.

`acyclic_peels_empty` is the missing native adapter. `native_forest_actual` then reconstructs a genuine integer directed graph with both prescribed marginal histograms and injective differences from any bounded joint rational solution. `unit_support_acyclic` gives a native concrete family (unit edges along ℤ), and `path_actual` verifies an actual positive pair-gap example.

Independent exact forest check: all simple canonical supports on 0..N−1, N=0..6. DSU classified 3272 forests; leaf deletion indeed emptied each. 429304 half/integer edge assignments checked (363315 had a fractional bit); 65989 assignments had integral degree vectors, all with integral bits. These checks complement, not replace, the native Lean proof.

The unicyclic native decomposition (tree after one edge deletion, extract unique cycle path and prune every off-cycle leaf) is a separate missing adapter. This PR claims only native forest acyclicity → PeelsTo, not the reverse, not arbitrary rank, no exponent result. Existing Mathlib tree component, degree-one, acyclicity anti lemmas and #561 credited.
