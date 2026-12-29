# Finite C9 outer-graph exploration for Erdős #934

**This is an untrusted numerical/combinatorial search, not a Lean proof, not an Erdős problem resolution, and not a registry submission.** It is intended to isolate tractable native checker obligations.

## Exact graph boundary

The existing Lean reduction concerns a cubic-on-support simple graph of girth at least six, 48 edges, and no pair of edges whose endpoints have distance at least four. The support has 32 vertices. The remaining case has a distinguished 9-cycle, with $m=7,8,9$ distinct neighboring spokes. The model here enumerates only $m=8,9$. For $m=8$, the unique double spoke is normalized to cycle labels 0 and 4; its two orientations are covered by this identification. For $m=9$, each cycle vertex has a separate spoke.

Let $t$ denote the number of **unordered** direct edges among the spokes. The native global tariff bounds imply $t\le 3$ for $m=8$, $t\le 4$ for $m=9$. An independent native Lean theorem already excludes $m=8,t=3$: [exact source and replay](https://github.com/Svyable/500/actions/runs/52475500983).

For each outer vertex, $q$ is its number of distinct spoke parents, $\ell$ the number of raw cycle labels of those parents, and $d=3-q$ its remaining degree. The exact numerical necessary bounds are:

- Total spoke-parent incidences $Q_0=3m-9-2t$; outer vertices $O=23-m$.
- If shared parent masks contribute $R=\sum(q-1)$, then the number of positive outer vertices is $P=Q_0-R$, and blank vertices $Z=O-P$.
- Directed PP minus BB incidence totals equal $3P-Q_0-3Z$.
- With $L=\sum(q-1)\ell$, PP weighted cost is at most $(62m-390-34t)/2-4L$; cost of an unordered PP edge $uv$ is $q_u\ell_v+q_v\ell_u$.
- The per-cycle-edge Boolean arc tariff requires $(3O-Q_0)/2\le\sum_z d_z(a4_z+2a2_z)$, with the corresponding arc bit of each mask. These constraints are necessary; the numerical file does not prove the actual graph-to-coordinate correspondence.

## Search stages

1. Enumerate all allowed direct spoke edges and shared parent masks, retaining degree, short-cycle and all cycle-edge/spoke-edge distance requirements. For nine spokes, direct cores are quotiented by the dihedral symmetries of the distinguished cycle. With zero direct edges, parent-mask multisets are additionally quotiented by those same 18 transformations.
2. Enumerate PP edges by finalizing one positive vertex at a time. The cost and exact remaining incidence bounds are necessary. A finalized positive vertex requiring a blank neighbor must have a possible local cross row covering its required arcs; any future PP arc used in this test is an optimistic overapproximation. If two distinct blank rows are needed, their other positive labels must be disjoint, since a common second positive would form a four-cycle. This excludes no actual completion.
3. Enumerate feasible BB degree multisets, using at most six blanks. Sort blank labels by degree, a labeling choice which does not affect existence. Compute static cross domains and discard empty domains or Hall-capacity violations. Enumerate all remaining BB graphs and cross rows with actual incremental girth and remaining degrees.
4. On each fully constructed graph, test all edge pairs by endpoint BFS to depth three. Surviving graphs with a far edge are **not** counterexamples; a graph with no such pair is flagged, not silently discarded.

This is a finite, integer-only exploration. Node limits are explicit, and a cutoff is a failed exploration rather than a proof. The 32-bit representation is unsigned, and the support has exactly 32 labels.

## Prior exploratory results

The earlier direct-count runs had zero uncovered completed graphs and no node caps reached. Numbers below are counts from those exploratory runs; the consolidated script adds stronger safe pruning, so intermediate counts may differ.

| Spokes | Direct edges | Eligible parent frames checked | Full leaves with far-edge witness | Result |
|---:|---:|---:|---:|---|
| 8 | 0 | 568 (two additional tariff-pass frames impossible by minimum PP cost) | 680 | computational |
| 8 | 1 | 625 | 0 | computational |
| 8 | 2 | 108 | 0 | computational |
| 8 | 3 | not counted | not counted | actual native Lean case exclusion |
| 9 | 0 | 693 dihedral representatives | 8,936 | computational |
| 9 | 1 | 8,773 (34 rejected by arc tariff) | 6,068 | computational |
| 9 | 2 | 8,914 | 614 | computational |
| 9 | 3 | 3,802 | 0 | computational |
| 9 | 4 | 516 (before final arc tariff) | 0 | computational |

The consolidated implementation was independently exercised for 8/2 and 9/4. It reproduces the 42/374/108 direct/demand/tariff counts for 8/2, then reduces to 84 PP candidates, 248 BB degree patterns, eight residual choices and 16 cross nodes, with no leaf. For 9/4, it reproduces 864 cores/57 dihedral representatives and 516 demand-pass frames; 73 survive the tariff, 24 PP candidates and four residual BB graphs, eight cross nodes, zero leaves.

## Reproduction and next native work

```sh
node c9-exploration.mjs 8 2
node c9-exploration.mjs 9 4
# Full profile checks can take longer:
node c9-exploration.mjs 9 0 1000000
```

The main remaining proof obligation is native necessity/completeness for the actual graph coordinate transport and a certified finite checker covering all the eight/nine-spoke frames. The finalized-positive two-row condition is a promising compression of the checker search. The present script is not a trusted checker, and passing it cannot discharge that obligation. No claim about the original conjecture, the global value (h_4(3)), or registry acceptance follows from this artifact alone.
