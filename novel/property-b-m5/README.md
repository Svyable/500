# Atlas · Property B, 5-uniform hypergraphs

**Verdict: EXACT WALL.** The target bound m(5) ≤ 50 was not reached. The
1969 bound of 51 stands. What is new is an exact rule for the 16-edge half
of the 1969 construction, proved in Lean, and finite evidence that the
construction's template cannot go below 51.

## Target card

* **Problem.** m(n) is the least number of edges of an n-uniform hypergraph
  that is not 2-colourable (does not have Property B). Known values:
  m(3) = 7, m(4) = 23. For n = 5 the record is 29 ≤ m(5) ≤ 51.
* **Sources.** Upper bound: Abbott and Hanson (1969), the recurrence
  m(n) ≤ 2^(n−1) + n·m(n−2), as restated in Mathews, Panda and Shannigrahi,
  [arXiv:1308.5766](https://arxiv.org/abs/1308.5766), which lists improving
  m(5) as open. Lower bound: Aglave, Amarnath, Shannigrahi and Singh,
  [Australas. J. Combin. 76 (2020) 73–86](https://ajc-new.maths.uq.edu.au/pdf/76/ajc_v76_p073.pdf).
* **Closure would be** a 5-uniform hypergraph with 50 distinct edges and no
  proper 2-colouring, checked in Lean (THEOREM m(5) ≤ 50), or a proof that
  m(5) = 51.
* **Toolchain.** Lean v4.36.0, core only (no Mathlib). Namespace
  `ProofAtlas500.PropertyB`, file [PropertyB5.lean](PropertyB5.lean).
  Replay: `bash check.sh` (about 3 minutes).

## What Lean proves

Both theorems depend only on `propext`, `Classical.choice` and `Quot.sound`.
There is no `sorry` and no compiled evaluation; finite checks use
`decide +kernel`.

### `m5_le_51` (donor transport, not new)

```lean
theorem m5_le_51 : ∃ E : List (List (Fin 17)), E.length = 51 ∧ E.Nodup ∧
    (∀ e ∈ E, e.length = 5 ∧ e.Pairwise (· < ·)) ∧ ¬ TwoColorable E
```

The witness `ah51` is the Abbott–Hanson construction: the Fano plane on
vertices 0–6 as a 3-uniform core, U = {7,…,11}, V = {12,…,16}. Its edges are
{u_i, v_i} ∪ L for every pair i and Fano line L (35 edges) and the 16-edge
U–V block described next. The kernel checks all 2^17 colourings in 32 blocks;
`exists_code` and `mono_of_any` carry the bitmask check back to colourings
`Fin 17 → Bool`. Edges are strictly increasing lists, so distinct lists are
distinct 5-sets.

### `forcesMono_iff` (original)

The U–V block has vertices u_i = i, v_i = i + 5 (i < 5) and 16 edges: U,
U_K ∪ V̄_K for |K| = 1, and V_K ∪ Ū_K for |K| = 2. Give each pair two flags:
r_i forbids u_i, v_i both red and b_i forbids them both blue.

```lean
theorem forcesMono_iff (r b : Nat) : ForcesMono r b ↔ Shape r b
```

Every colouring of the block that respects the flags has a monochromatic
block edge exactly when the flags have one of three shapes:

1. r_i for all five pairs;
2. b_i for all five pairs;
3. r_i and b_i together at four of the five pairs.

The 1969 argument uses only shapes 1 and 2. Shape 3 is new, and the
"only if" direction shows nothing else works: if r misses pair i and b
misses a different pair j, `witness i j` is an explicit proper colouring.

## The template reduction (paper argument)

Fix a core vertex set X and 3-uniform families S_1, …, S_5 on X, and let H
be the U–V block together with the edges {u_i, v_i} ∪ T for T ∈ S_i.
A colouring of H is a colouring χ of X plus a colouring of U ∪ V. The edge
{u_i, v_i} ∪ T is monochromatic exactly when u_i and v_i share a colour c and
T is c-monochromatic under χ. So set r_i (b_i) when some triple of S_i is
red (blue) under χ. By `forcesMono_iff`:

> H is not 2-colourable if and only if, for every colouring χ of X, all
> S_i contain a red triple, or all contain a blue triple, or four of the
> S_i contain both a red and a blue triple.

Abbott and Hanson take every S_i to be the Fano plane, which costs
5 · 7 = 35 edges, and 35 + 16 = 51. To reach 50 inside this template one needs
|S_1| + … + |S_5| ≤ 34. Then some S_i has at most 6 triples, so it is
2-colourable (m(3) = 7), and every proper colouring of that S_i must give the
other four families triples of both colours. This is the exact wall.

## Finite evidence (untrusted search, not in Lean)

Scripts are in [search/](search/). None of these results is a theorem here.

* **Template, core side.** [tsat.py](search/tsat.py) encodes the boxed
  condition with SAT (CaDiCaL via python-sat). There is no solution with
  |S_1| + … + |S_5| ≤ 34 on |X| = 7 or 8 core vertices. |X| = 9 did not
  finish in 10 minutes.
* **Template, block side.** [block.py](search/block.py): no 5-uniform
  hypergraph on the 10 paired vertices with 15 or fewer edges forces a
  monochromatic edge under both "no pair red–red" and "no pair blue–blue",
  so the 16-edge block is minimum there. [good.py](search/good.py)
  re-derives the three shapes by brute force.
* **Other group sizes.** [beta.py](search/beta.py) tries the same
  recursion with groups of size g joined to an m(5 − g) core:
  to beat 51, g = 2 with 4 groups would need a block of at most 22 edges,
  g = 2 with 6 groups at most 8, and g = 4 with 2 groups at most 48. SAT
  says none exists. g = 3 with 4 groups (block of at most 38 edges on 12
  vertices) did not finish in 10 minutes.
* **Unstructured search.** [cyc.c](search/cyc.c) and
  [cyc2.c](search/cyc2.c): no non-2-colourable 5-uniform hypergraph with at
  most 50 edges is a union of cyclic orbits on 10–16 vertices (up to 5, 4 or
  3 orbits) or of two cyclic orbits on 17–25 vertices.
  [sa.c](search/sa.c), simulated annealing with 50 edges, never came close:
  the best hypergraphs on 11 and 12 vertices still had 112 and 164 proper
  colourings (vertex 11 or 12 fixed), and starting on 17 vertices from the
  51-edge construction minus one edge (325 proper colourings) it found
  nothing better.

## What remains

* A 50-edge construction must leave this template: change the block, let
  pair edges use vertices of U ∪ V, or use a core that is not split by pairs.
* Inside the template, a proof that |S_1| + … + |S_5| ≥ 35 for every core
  size would make its optimality complete. The SAT runs cover |X| ≤ 8 only.
* m(5) itself stays open between 29 and 51.
