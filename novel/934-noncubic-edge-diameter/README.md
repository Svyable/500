# Erdős #934: subcubic edge diameter four

The FC problem uses all cross-endpoint distances at least t; failure at t=4 means line-graph diameter at most four. We prove a sharp restricted result: in any graph of maximum degree at most three, if it has a nonisolated vertex of degree at most two and no far edges at t=4, then there are at most 46 edges. This is sharp: subdivide one edge of the generalized quadrangle GQ(2,2), whose duad–syntheme incidence graph is cubic on 30 vertices with 45 edges, as discussed in Cambie–Cames van Batenburg–de Joannis de Verclos–Kang, [arXiv:2103.11898v2 §2](https://arxiv.org/html/2103.11898v2).

The proof grows nonbacktracking cones from a root edge. Each first-side child count is at most two, and at the deficient endpoint at most one. The resulting radius-four edge set has at most 31+16−1=46 edges. The reverse cone-to-metric implication ensures the witness checks genuine endpoint distance, not a surrogate.

For arbitrary subcubic graphs the same argument gives 61 edges; a graph with >46 edges and no far pair is cubic on its nonisolated vertices, hence has a multiple of three edges. The unresolved cubic possibilities are 48,51,54,57,60. No full resolution of h_4(3), new historical priority claim, Palomar registration or upstream opening is claimed here. Existing exact h_3(3) and h_3(4) results are distinct.

Certification pending exact-head warning-fatal CI and independent kernel replay.
