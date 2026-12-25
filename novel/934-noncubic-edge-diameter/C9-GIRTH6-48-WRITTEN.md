# C9-rooted girth-six exhaustive extension (written reduction + exact search)

**No Lean closure claimed.** The current exact numerical theorem is still #507 47 ≤ h₄(3) ≤ 49. The four-cycle equality proof and the written C5 exclusion live separately on this held successor. A C9-free subcubic graph has ≤45 edges by CCJK22, arXiv:2103.11898v2, Theorem 10; the cubic specialization now has a direct, independently kernel-replayed proof `cubic_no_nine_le45` in `NoNineBudget.lean` (dde1063, Actions 51851231133). The stated literature credit is retained.

Assume an actual cubic-on-active-support no-far graph has 48 edges and girth≥6 and contains a C9. Active order is 32, and the C9 has no chord (a chord has cyclic separation ≤4 and creates a cycle≤5). Each of nine cycle vertices has one outside neighbor. Two cycle labels may share an outside spoke only when their cyclic distance is 4 (else a cycle≤5); a triple is impossible. Thus the nine labels partition into singleton/double groups, the latter distance4. Enumerate all 76 partitions modulo the dihedral coordinate choice: nine orbits, of sizes (number of outside spokes) 5:1, 6:3, 7:3, 8:1, 9:1. No graph automorphism is assumed; a rotation/reflection merely renames the rooted frame.

For each partition, enumerate all direct edges between spoke groups. Cubic residual degrees are exact; adding an edge whose endpoints already have distance≤4 would create a forbidden cycle≤5. Canonicalize these direct sets only under the dihedral stabilizer of the partition.

All remaining vertices may be named by the subsets of spokes adjacent to them. Nonempty label sets have size≤3. The same pair of spokes cannot occur in two distinct label sets (four-cycle), so labels of size2/3 are distinct sets. Enumerate these sets in fixed order, consuming exact residual spoke slots. Adding a new common child to two spokes of current distance≤3 creates a cycle≤5, so reject. Label order is a coordinate choice; fill remaining singleton slots and zero labels to the required 32 active vertices. This exhausts the actual spoke-to-outer incidence.

A useful sound preliminary prune: for each actual core edge versus a C9 edge, if their endpoints are mutually farther than 3 in the current core, any short route appearing after adding outer vertices must use a new child in a path x_i→y→x_j→c_j, with x_i an endpoint of the core edge, x_j a spoke attached to an endpoint of the C9 edge. Neither a route starting at a cycle endpoint nor a route through two outer vertices can traverse the necessary layers in ≤3. Therefore a new common child must meet the two specified disjoint spoke sets. Each group of possible child labels covers an explicit finite bitmask of these demands; the unprocessed suffix must cover every unpaid demand. This is a necessary condition, not assuming that local coverage is sufficient.

For each surviving child-label frame, all unknown edges are among the remaining outer vertices. Search uses exact integer bitsets of actual partial edges, exact residual degrees, and candidate edges allowed by girth. Add all candidates to form a supergraph. If two actual edges are far even there, no completion can work; if a candidate edge is far from an actual edge in the supergraph, it cannot be in a successful completion and can be deleted. Repeat to a fixed point. A candidate shortage kills any branch. Choose one residual vertex and enumerate all remaining neighbor subsets of its required size. Swapping exact open-neighborhood twins with the same residual degree and normalized candidate domain preserves the partial graph and candidate relation, giving a bijection of potential completions; one may choose counts per class. Each actual edge added is again checked for forbidden short cycles. At a full cubic leaf, check actual edge distances, not the optimistic graph.

These reductions are reversible up to explicit coordinate renaming: any actual valid graph induces one partition/direct frame, one child-label frame, and one complete outer graph; every prune excludes only impossible completions. The search returns no leaf/witness for these inputs. Its code and counters are **not** a kernel proof of that soundness argument.

## Independent exact finite controls

The streamed V8 direct-frame/label/outer searches gave the following receipts. A second implementation additionally normalizes child labels under the direct-frame stabilizer; its smaller counts are listed where available. Neither uses SAT or an untrusted solver.

| distinct spokes | canonical direct frames | raw child frames | stabilizer-canonical child frames (independent) | outer DFS nodes | full cubic leaves |
|---:|---:|---:|---:|---:|---:|
|5|1|9|6|137 (independent); 248 (raw)|0|
|6|9|301|227|5,828 (independent)|0|
|7|41|6,359|4,583|247,965 (raw); 130,385 (independent)|0|
|8|106|48,046|not separately counted|1,337,592 (raw)|0|
|9|214|233,347|119,829|1,095,019 (independent)|0|

The raw m8 search checked every one of 48,046 label frames, including 17,697 initial optimistic failures, and exhausted 1,337,592 DFS nodes (968,440 far-prunes, 41,433 degree-prunes, 63,128 sequential girth prunes). The independent m9 search checked 214 direct frames, 1,585,577 group recursion nodes, 233,347 raw frames, 119,829 stabilizer-canonical frames, 48,043 optimistic survivors, 1,095,019 DFS nodes (800,575 far-prunes, 40,506 degree-prunes), no completed cubic leaves. The portable script here replays the raw, non-stabilizer child search in sharded streaming form; exact aggregate counter coverage is checked by CI.

The positive control is the actual 45-edge generalized quadrangle incidence graph (duads and synthemes of a six-element set), cubic with girth eight and no far edges. C10 is a far-edge negative control; C5 is a girth-six negative control. These test actual graph predicates.

## Consequence and remaining proof gates

Together with C4 equality, the written C5 Book proof, and the external C9-free bound, this would exclude all 48-edge cubic obstructions. The earlier certified noncubic ceiling is 46 and the actual 46-edge witness is certified; the final graph theorem would imply h₄(3)=47 (the 49-edge theorem already rules out larger cases). **Do not announce this numerical equality as Lean-certified.** The C9-free cubic bridge is now certified as above. Actual `Cycle9Frame.canonical_spoke_frame` and spoke-representative extraction are independently replayed at eb0aefc (Actions 51852071775); all-coordinate and outer-label transport, search soundness and kernel verification of all enumeration shards, and final C5 graph transport remain required. The actual four-star decomposition `Cycle5Frame.actual_star_graph` is independently replayed at eb0aefc as well. This does not certify the complete finite search.
