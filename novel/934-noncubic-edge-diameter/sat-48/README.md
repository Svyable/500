# Erdős #934, 48-edge case: SAT exclusion with checked DRAT proofs

**Scope.** This is a computational certificate, not a Lean proof. It shows, with
DRAT proofs checked by `drat-trim`, that no cubic graph on 32 vertices has line-graph
diameter at most 4 (no two edges with all four cross endpoint distances ≥ 4, the FC
endpoint-distance semantics of a far pair). Together with the Lean theorem
`Erdos934Subcubic.far_edges_of_49` (#507: 47 ≤ h₄(3) ≤ 49) this gives
**h₄(3) = 47 computationally**. The Lean status stays 47 ≤ h₄(3) ≤ 49 until the
48 case is kernel-checked (#514 is the Lean lane for it).

## Reduction to a finite search (all from Lean already in this folder)

A 48-edge subcubic graph with no far pair is cubic on its active support
(`edge_card_four_low_le`, as used inside `far_edges_of_49`), so by
`active_degree_sum` it has exactly 32 active vertices, all of degree 3. Deleting
isolated vertices changes no distance between active vertices. The active graph is
connected: two edges in different components are at infinite distance, hence far.
So it suffices to show that no connected cubic graph on 32 vertices has diameter-4
line graph.

## Encoding A (`sat934.py`, `cases.py`, `dump.py`)

- `A(i,j)`: adjacency; every vertex has degree exactly 3 (sequential counter).
- `D2(i,j) → A(i,j) ∨ ∃k (A(i,k) ∧ A(k,j))`, `D3(i,j) → D2(i,j) ∨ ∃k (A(i,k) ∧ D2(k,j)) ∨ ∃k (A(j,k) ∧ D2(k,i))`.
  Only the implication toward a real short walk is encoded, so a true `D3` is a real
  distance ≤ 3.
- For every pair of vertex-disjoint edges `ab`, `cd`: `D3(a,c) ∨ D3(a,d) ∨ D3(b,c) ∨ D3(b,d)`.
  Edges sharing an endpoint are never far.
- BFS symmetry breaking: the parent of `v ≥ 1` is its smallest-labelled neighbour, it
  is smaller than `v`, and parents are nondecreasing in `v`. Every connected graph has
  such a labelling (BFS from any root, children of each vertex numbered consecutively
  in any order).

**Case split by girth** (each case fixes the root and the order of some children,
which BFS leaves free):

| case | assumption | forced edges | why it is without loss |
|---|---|---|---|
| g3 | a triangle | `0-1, 0-2, 1-2` (via `1-2`) | root on the triangle, its two triangle neighbours numbered first |
| g4 | triangle-free, a 4-cycle | `1-4, 2-4` | root on the 4-cycle `0-x-y-z`; `x=1, z=2`; `y` is a child of 1, numbered first |
| g5 | no 3-, 4-cycles, a 5-cycle | `1-4, 2-6, 4-6` | root on the 5-cycle; layer 2 is `4..9` with children of 1, 2, 3 in pairs |
| g6c | no 3-, 4-, 5-cycles, a 6-cycle | `4-10, 6-10` | root on the 6-cycle; the antipode is the first child of 4 |
| g7 | no 3-, 4-, 5-, 6-cycles | none | 6-cycles excluded by "at most one 3-edge path per vertex pair" |

The g3 case is used to justify triangle-freeness in g4–g7; the five cases cover every
cubic graph.

## Results

| vertices | case | CaDiCaL | DRAT size | drat-trim |
|---|---|---|---|---|
| 32 | g3 | UNSAT, 2 s | 7.1 MB | VERIFIED, 0.9 s |
| 32 | g4 | UNSAT, 2 s | 6.1 MB | VERIFIED, 1.5 s |
| 32 | g5 | UNSAT, 3 s | 9.4 MB | VERIFIED, 3.2 s |
| 32 | g6c | UNSAT, 74 s | 93 MB | VERIFIED, 124 s |
| 32 | g7 | UNSAT, 544 s | 388 MB | VERIFIED, 896 s (1,912,334 core lemmas) |
| 34 | g3–g7 | UNSAT, 2 / 2 / 4 / 19 / 69 s | — | (control only) |

CNF and DRAT hashes are in `SHA256SUMS`. CNF generation is deterministic (regenerated
`32_g3.cnf` matches its hash). CaDiCaL 601d873, drat-trim 2e3b2dc, python-sat 1.9.dev27.

## Controls

1. **Positive control at 30 vertices.** The same encoding is SAT at 30 vertices (plain
   and g7); `checkmodel.py` confirms a cubic, connected, girth-7, 45-edge graph with 0
   far pairs, consistent with the known extremal graph (Cambie–Cames van Batenburg–de
   Joannis de Verclos–Kang, arXiv:2103.11898v2 §2).
2. **Far clauses removed.** At 32 vertices g5, g6c, g7 become SAT; the models are cubic
   connected graphs of girth exactly 5, 6, 7 with 228, 143, 81 far pairs, so the case
   clauses do not over-constrain.
3. **Case split tested on real graphs** (`validate.py`). Cubic graphs of each girth
   class (random 3-regular graphs and randomly relabelled control models) were
   relabelled by the written procedure above, all edge variables fixed, and the
   remaining clauses solved: 20/20 (g3), 20/20 (g4), 10/10 (g5), 6/6 (g6c), 6/6 (g7) SAT.
4. **34 vertices.** All five cases UNSAT, agreeing with the Lean theorem
   `cubic_fiftyone_impossible` (#507).
5. **Second encoding** (`encB.py`: exact-equivalence distances, tree-based symmetry
   breaking). Its 30-vertex g7 run is SAT with a valid 0-far model; its 32-vertex runs
   did not finish in the time given, because its symmetry breaking is much weaker. It
   is a control, not part of the certificate.

## Replay

```
pip install python-sat networkx
for c in g3 g4 g5 g6c g7; do CADICAL=cadical DRATTRIM=drat-trim ./prove.sh 32 $c; done
python3 validate.py g4 1 20   # needs cnf/32_g4_ctrl.* from `python3 dump.py 32 g4 control` and the control models
```

## What remains

A kernel-checked proof of the 48 case (see #514), or a Lean-checked DRAT/LRAT replay
of these five proofs.
