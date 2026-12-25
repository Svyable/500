# Reverse repair at a fixed order

Candidate Lean package, no claim about novelty or closure of Erdős 600.
The endpoint is the existing ratio question (FC ErdosProblems/600.lean),
not a replacement conjecture. This is separate from #304's insertion
and subsequence result and #316's growth ladder.

For a triangle-covered graph with page cap r, let S be the number of
edges in exactly r triangles. The ledger lists every edge once and
each triangle once as a triple of its unordered edges. For the minimum
deletion count D restoring cover and cap r-1, the theorem is

    S <= (2*r+1)*D,   D <= (2*r+1)*S.

The lower proof charges each removed edge to itself plus the two
other edges in every triangle it originally met. Every saturated edge
must be removed or lose a triangle. The upper algorithm deletes all
saturated edges, then any edge having no remaining pages. Orphan
deletion changes no surviving triangle. The implementation applies
to finite triangle ledgers, with an explicit four-vertex complete-graph
consumer using the unordered edge representation.

For fixed r, this proves that deletion-only repair has o(m) cost
if and only if the saturated edge fraction tends to zero. To prove
the ratio of extremal thresholds using this route, one must find
optimizers at cap r whose saturation fraction tends to zero at every
large n; the ledger says nothing about whether such optimizers exist.

Dense-saturation control: take the product K_(r+2) with the graph on
t ternary coordinates, joining words differing in every coordinate.
Every edge has r pages; m=(r+2)(r+1)*6^t/2. The lower bound forces
a nonzero fraction of edge deletions; it is not a counterexample to
the extremal ratio conjecture since these graphs need not be optimal.
Independent Python controls verify this construction for r=2,3,4 and
t=1,2,3. At r=2, t=3, there are 108 vertices, 1296 edges and D>=260.

Verification gate: existing erdos600-gap workflow runs the complete
warning-fatal build and exact axiom allow-list, fresh kernel replay and
deterministic source-archive replay. Candidate until exact-head CI passes.
