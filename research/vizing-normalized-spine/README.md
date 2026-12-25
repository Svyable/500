# Normalized Vizing bound: the exact scalar spine

Abdul Rahim Iqbal's December 2026 randomized two-packing theorem gives a graph-product domination factor (39−√21)/50 > 2/3. We isolate the dimensionless four-coordinate optimization and work backward from the equality case. Credit: [Iqbal, source pin](https://github.com/abdulrahimiqbal/vizing-bound/tree/395bf2a38705069cfdb34ef6d133c8a4fc1f06c0), [registered statement](https://palomar-registry.org/entry?id=PALOMAR-2026-12-25-000034&version=1).

Candidate Lean result: in the scalar domain 0≤a≤b≤1, 0≤c≤d≤1, the maximum of the four Iqbal/Hou–Lu tariffs is at least C=(39−√21)/50; its sublevel at C consists exactly of the diagonal point a=b=c=d=t=(9−√21)/10. The written proof decomposes the slack into nonnegative products and uses strictness off that point. This does not assert equality in the original graph-product theorem.

## Can the four graph statistics rule out the minimizer?

Two small real graph controls:

* C4 has domination number 2, packing number 1, and two-packing function maximum 2.
* The 15 nonzero vectors in F2^4 with closed adjacency given by perpendicularity or equality have domination number 3, packing number 1 and two-packing maximum 2. Every three vertices, repetitions allowed, have a common closed neighbour. Every pair fails to dominate; {1,2,3} (nonzero binary indices) dominates. All finite relations are checked exactly.

The written disjoint-union argument: m copies of C4 and n copies of the binary graph have both normalized ratios equal to (m+n)/(2m+3n). These exact rational ratios are dense in [1/3,1/2], which contains t. This shows why merely denying an irrational exact extremizer cannot give a *uniform* improvement. A stronger Vizing approach must include another graph constraint or a sharper graph-product tariff. It is not a counterexample to Vizing's conjecture, and the density/lift is still written rather than Lean-certified.

Standalone Lean 4.36.0 / pinned Mathlib. Exact-head build, warning-fatal source, independent leanchecker and named axiom audit required before marking the candidate certified. Independent Python exhausts the finite graph controls with both normal and optimized execution.
