# Exact endpoint reduction, verification pending

Source-only bridge above #614 (304d2225fc1c60cbe4738a290ff8dd6c7aa8ba0c).
No SAT result is asserted in Lean. The proposed `threshold_47_iff_fin32`
equivalence reduces the native FC-shaped threshold to a cubic graph on
32 vertices with girth at least six. `threshold_47_least` is conditional
on this finite exclusion, not a verified closure.

## Mathematical reduction checked against pinned source

- FC `Erdos934.HasFarEdges` is definitionally the same endpoint-distance
  predicate as `EdgeDiameter.HasFarEdges`, with infinite distances across
  disconnected components. The threshold set is the same at (4,3), using
  set cardinality in the statement.
- A nonisolated vertex of degree at most two forces at most 46 edges by
  `edge_card_four_low_le`. Thus a no-far graph with at least 47 edges is
  cubic on active support. The established `far_edges_of_49` caps it at 48.
  Handshaking `active_degree_sum` gives 3|edge count, hence exactly 48
  edges and exactly 32 active vertices. This is why ruling out 48 proves
  the upper bound **47**, not just 48.
- Deletion of isolated vertices retains all walks with active endpoints,
  hence preserves extended distance. Relabeling using a graph isomorphism
  retains the endpoint-distance predicate exactly. All degrees are three
  after inducing on support.
- The triangle bound is 40 edges, not 48 or 51. The existing actual
  `Cycle4Frame.no_four_cycle_48` and `Cycle5Frame.no_five_cycle_48`
  theorems exclude C4 and C5 at 48; the latter needs the girth-five
  premise obtained from the first two exclusions. The new bridge
  composes these with actual cycle extraction reused from FullEndpoint.
  This leaves only girth ≥6; the C9-specific canonical search of #514 is
  unchanged.
- `Witness.sharp_noncubic` proves a 46-edge graph (classical CCJK22
  subdivision example), so every threshold below 47 fails.

## SAT certificate boundary

The external computational report #614 has hashes and regeneration
instructions but the checked DRAT proof files themselves are not in
that commit. They cannot be substituted by the report as kernel evidence.
We audited the exact Python encoding A and case constraints.

For an actual counterexample the required direction is graph -> satisfying
assignment. Assign A to actual adjacency, D2/D3 to actual short-path
predicates, p/q/q2 to their witnessed component relations. This satisfies
the one-way distance support clauses because a shortest path of length
at most three provides one disjunct, and the no-far predicate supplies
one endpoint distance <4 for disjoint edges. Shared endpoints need no
extra clause. The degree-equals-three PySAT sequential-counter auxiliary
variables must separately be assigned or formally proved to extend each
actual 3-neighbor row. The BFS labels are not arbitrary labels: order
vertices by first discovered parent, parents in nondecreasing order.
In girth six, a root on a C6 has three distinct first neighbors; second
layer has six distinct children since triangles/C4 are absent. Number
the two cycle neighbors as 1,2 and their cycle children as 4,6. Their
common antipode has no neighbor among 0..3 (would create a cycle of
length ≤5), so its first parent is 4 and it can be the first discovered
child of 4, number 10. This justifies the exact g6c unit clauses.
In girth ≥7, any distinct simple three-edge paths with common endpoints
and different first neighbors would contain a cycle of length ≤6;
thus the T clauses are satisfiable by actual path-existence predicates.
Under no 3-, 4-, 5-cycles, a C6 itself gives distinct first neighbors
for opposite endpoints. The code constrains first neighbors, not an
unconditional uniqueness assertion for arbitrary walks.

These are mathematical WLOG arguments, not a machine-checked
equivalence with the PySAT integer CNF numbering. The crucial remaining
proof is a certificate verified on exactly the encoded CNF (including
the degree auxiliary encoding and BFS normalization). Alternatively the
existing native C9-search checker could discharge the same finite goal.
There is no claim that an external solver or a reported hash proves
a Lean theorem. In particular, converting the 388 MB g7 DRAT file to
LRAT without certifying the exact formula semantics would not suffice.

## Verification state

Local Lean/cache unavailable at authoring. The focused hosted gate
compiles the actual imported source closure, performs a warning-fatal
check, audits 13 named statements and independently replays the module.
Until a successful exact-head workflow, this file is a candidate only.
Even a green bridge will leave the explicit finite goal unproved.
No registry, FC submission, main merge or priority claim.

## First gate and scoped repair

Run 52423681737 built all imported source modules, including both native
short-cycle exclusions, to the new bridge. It failed on a local
universe-polymorphic isomorphism helper, unelaborated membership iff
projection, and degree-vs-finset rewrite. The isolated repair uses the
two explicitly typed isomorphism directions, unfolds support membership
by a typed existential, and changes the degree goal before rewriting.
No theorem statements or hypotheses changed. First-gate diagnostics are
not successful named audits; the single repair gate remains pending.

Independent BFS controls: 142 generalized Petersen graphs G(n,k),
5≤n≤25 and 1≤k<n/2, degree 3. All 15,050 oriented shortest cycles in
girth 3–6 across these graphs satisfy their forced unit clauses and the
BFS parent ordering after the prescribed relabeling. Removing forced
ordering fails 11,702 checks. All 19,992 simple three-edge paths in
40 girth-≥7 graphs satisfy the distinct-first-neighbor uniqueness check.
These are independent finite controls, not exhaustive graph search or
LRAT verification.
