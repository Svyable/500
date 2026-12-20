# Atlas · Property B, 5-uniform hypergraphs

**Verdict**  The fixed U–V template has minimum 51 for every finite core.
The 51-edge construction is kernel checked. [Pairs.lean](Pairs.lean)
identifies the exact bipartite list-colouring obstruction and proves the
bound given `Choosable13`. [Compress.lean](Compress.lean) reduces that theorem
to palettes of at most nine colours. Below we prove that input on paper and identify
the construction at equality. The unrestricted question m(5) ≤ 50 remains open.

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
  Replay with `bash check.sh`. The script builds each module, audits the
  declarations and replays the modules with `leanchecker`.

## What Lean proves

The audited theorems depend only on `propext`, `Classical.choice` and `Quot.sound`.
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

## The template reduction

Fix a core vertex set X and 3-uniform families S_1, …, S_5 on X, and let H
be the U–V block together with the edges {u_i, v_i} ∪ T for T ∈ S_i.
A colouring of H is a colouring χ of X plus a colouring of U ∪ V. The edge
{u_i, v_i} ∪ T is monochromatic exactly when u_i and v_i share a colour c and
T is c-monochromatic under χ. So set r_i (b_i) when some triple of S_i is
red (blue) under χ. By `forcesMono_iff`:

> H is not 2-colourable if and only if, for every colouring χ of X, all
> S_i contain a red triple, or all contain a blue triple, or four of the
> S_i contain both a red and a blue triple.

### A complete bipartite graph for each pair

For distinct i and j, use the triples of Sᵢ as the lists on the left of
a complete bipartite graph and those of Sⱼ on the right. A proper list
colouring chooses an element from each triple so that the sets of left
and right choices are disjoint. Colour all left choices blue and all right
choices red, filling unused core vertices arbitrarily. Family i then has
no red triple and j no blue triple. All three shapes fail. Conversely, any
failure of the three shapes gives distinct such i and j, and choosing a
blue entry from each left list and a red one from each right list gives
a proper list colouring.

This equivalence is `template_iff`. The proof quantifies over separate
colourings of the core and block. Its forward direction supplies the
actual block colouring `witness i j`, and its reverse uses `forcesMono_iff`.
It works without any restriction on the sizes of the lists.

If the template is not 2-colourable, every pair therefore gives a bad
3-list assignment. By the 13-vertex theorem below, each pair costs at
least 14 triples. Each family occurs in four of the ten inequalities, so

    4 ∑ |Sᵢ| ≥ 10 · 14,     ∑ |Sᵢ| ≥ 35,     16 + ∑ |Sᵢ| ≥ 51.

Equality forces all pair sums to be 14, hence each family has size 7.
These conclusions are `template_bound`, with the 13-vertex theorem as an
explicit premise. Count each distinct triple once in each family.

The equality case is rigid by the extremal classification of
[Fitzpatrick and MacGillivray (2005), Theorem 1.2, p. 115](https://combinatorialpress.com/article/ars/Volume%20076/volume-76-paper-8.pdf#page=3).
The bad pair must consist of the seven Fano lines on both sides, with
the same relabelling. Fixing one family therefore fixes the other four.
This identifies the Abbott–Hanson construction up to relabelling and
unused vertices. The classification is external to Lean.

### Why thirteen lists always suffice

This is the lower-bound direction of the theorem of
[Hanson, MacGillivray and Toft (1996)](https://combinatorialpress.com/article/ars/Volume%20044/volume-44-paper-14.pdf).
Here is a counting proof. Consider at most thirteen triples of colours
split across two sides. We need a partition of the palette so each triple
contains a colour assigned to its side.

Merge two colours that never appear together in a triple, until every
pair occurs. All lists retain size three. A successful split pulls back
by giving the two original colours the same side. At most 39 pairs occur,
so the reduced palette has size at most nine. The Lean proof of
`reduce_palette` implements this by merging a missing pair among the first
ten colours until at most nine remain.

For a palette with at most eight colours,
pad with unused colours to eight. Of the 70 splits into labelled parts of
four colours, each triple lies entirely on its forbidden side in just
five. Thus at most 65 splits are bad.

With nine colours pick a colour x occurring at most four times, since
there are at most 39 entries. Suppose a left lists and b right lists
contain x, and put t = a + b. Split the other eight colours four and
four. The lists omitting x forbid at most 5(13 − t) splits. If neither
assignment of x works after that, some left list and some right list
must both demand x. The other two entries of each must be on the
opposite side. Overlapping pairs cannot do this at all. For disjoint
pairs, only binom(4,2) = 6 splits can do it. The total number forbidden
is therefore at most

    5(13 − t) + 6ab ≤ 69 < 70

since t ≤ 4 and ab ≤ ⌊t²/4⌋. A good split gives the desired colouring
by choosing any allowed entry on each side.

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
* The counting proof of `Choosable13` and the equality classification remain outside Lean.
* m(5) itself stays open between 29 and 51.
