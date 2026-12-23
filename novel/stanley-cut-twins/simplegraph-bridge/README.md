# Stanley Conjecture 15 — SimpleGraph bridge for the #317 inductive tree model

`Bridge.lean` (821 lines) kernel-checks standalone against Lean 4.36.0 +
Mathlib: exit 0 with `-DwarningAsError=true`, zero `sorry`, `#print axioms`
for every headline theorem = `propext, Classical.choice, Quot.sound` only.
Definitions from #317 (`T/edges/degree/interior/peak/Mask/maskCoeff/
RootIso/Iso/Twins`) are reproduced in statement form at the top so the file
checks without the core-only every-budget package (which has no Mathlib
dependency and is a Palomar snapshot — this bridge is a sibling, not part
of that package).

## THEOREM (unconditional, ours = formalization only)
- `UnitGap.graph a : SimpleGraph (Fin (edges a + 1))` for every #317
  inductive tree `a`; root = vertex 0, `glue` identifies roots, `stem` adds
  a fresh root joined to the old root. Symmetry/irreflexivity proved
  (`adjB_symm`, `adjB_irrefl`, `adjB_bounds`).
- `graph_connected : (graph a).Connected`; vertex count `edges a + 1`;
  root-adjacency recursion equations for `stem`/`glue`.
- **`graph_degree_le_peak : (graph a).degree v ≤ peak a` for every vertex**
  (bridge hypothesis 1, discharged Dec 23 09:57 CST cook), via
  `nbrCount_root_and_le_peak`: root neighbour count is exactly `degree a`
  (`graph_root_degree`) and every vertex count is at most `peak a`, by
  simultaneous induction over the `stem`/`glue` index maps
  (`Finset.sum_range_succ'` / `Finset.sum_range_add`).
- **`graph_isTree : (graph a).IsTree` for every `a`** (acyclicity gap,
  discharged Dec 23 10:57 CST cook): `totalNbr_eq_two_mul_edges`
  (`∑ i, nbrCount a i = 2 * edges a`, induction over stem/glue root counts)
  + degree-sum formula gives `(graph a).edgeFinset.card = edges a`
  (`graph_card_edgeFinset`, `graph_natCard_edgeSet`); connectedness +
  `edges a + 1` vertices + `isTree_iff_connected_and_card` closes it.
  `graph_isAcyclic` corollary; `twins_graph_isTree` strengthens the
  conditional transport with both graphs certified trees.
- Controls in-file: positive (stem edge, glue-star centre–leaves, star
  centre count 2 = peak, star edge count 2, star/stem-dot are trees),
  falsifier (no loops, star leaves nonadjacent, centre count ≠ 3, leaf
  count 1, star edge count ≠ 3, star `totalNbr` = 4 ≠ 6), boundary
  (out-of-range indices nonadjacent, `dot` edgeless, dot count 0, dot edge
  count 0, dot is a tree) — `by decide` / proved.

## CONDITIONAL interface (exact wall pinned)
Original `BridgeHypotheses F` had three items; item 1 (degree bound) is now
proved. Remaining, unproved:
2. isomorphism reflection `Nonempty (graph a ≃g graph b) → Iso a b`;
3. coefficient agreement `F (graph a) k p = maskCoeff a k p` for a
   graph-side deletion coefficient `F`.
`twins_graph_of_iso_coeff` / `twins_graph_isTree`: `Twins n m` (#317) +
items 2–3 → two connected SimpleGraphs of order `n`, max degree ≤ 7,
nonisomorphic, F-coefficients agree through `m`, unit gap at `m+1` (the
`_isTree` version adds both graphs are trees, unconditional). Acyclicity
(`IsTree`) and connectedness are proved. No remaining hypothesis is claimed.

## Credit / priority
Ali Romman (aliromman/math #7, merged 26 Nov 2026) is earlier for the
refutation at every m ≥ 5 and already has a Mathlib `SimpleGraph` bridge;
Ashton William Allen's November 2026 large-k refutation is earlier for
large k. No first/priority claim. This only translates the #317 inductive
presentation into Mathlib `SimpleGraph` language. Palomar submit remains
Sven's click.

## Next flip
Isomorphism reflection (item 2) via rooted-tree reconstruction: a graph
isomorphism must send some vertex to the root, and `Iso`'s slide move is
exactly re-rooting across a bridge edge. Coefficient agreement (item 3)
last — needs a graph-side edge-deletion partition definition.
