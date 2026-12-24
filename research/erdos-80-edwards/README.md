# Erdős 80 — Edwards / Khadzhiivanov–Nikiforov book bound

**Verdict: THEOREM (classical formalization, full bound) + THEOREM
(exact stability identity + equality structure) + FALSIFIERS
(unconditional form is false; `H_{s,t}`-only equality classification
is false).** Erdős 80 growth remains OPEN;
nothing here is new mathematics or a submission-ready resolution.
Classical credit: Edwards (unpublished) / Khadzhiivanov–Nikiforov
(1979), as recorded by Bollobás–Nikiforov, *Books in graphs*,
arXiv:math/0405080, Theorem 1 / Corollary 2. No priority claim.
Palomar registration is Sven's click.

## What is proved (`Edwards.lean`, Lean 4.36.0 core only)

For a graph with `n` vertices, `e` edges, degrees `d(v)`, and
booksize `bk` (every edge in at most `bk` triangles):

- **`edwards`**: if **`e > n²/4`** then `bk ≥ 2e/n − n/3`,
  cross-multiplied `6e ≤ n² + 3n·bk`.
- **`edwards_six_mul_bk_gt`**: the jump above the bipartite
  threshold, `bk > n/6`.
- **`edwards_unconditional_false` (FALSIFIER)**: without the
  hypothesis the bound is false — `K_{7,8}` (`n=15, e=56, bk=0`,
  `4e=224 < 225=n²`) has `6e=336 > 225`. Kernel `decide`.
  This corrects the hypothesis-free prose in #421/#423 (the
  `H_{s,t}` family at `s ≥ 5` does meet `c_s > 1/4`, and equality
  `6e = n² + 3n·bk` holds there, so the bound is tight at `c_s`
  and closes the matching lower bound against #421).
- **`neighbourhood_pages_le` / `neighbourhood_pages_eq`** (the
  max-degree step named in #423): for every vertex `v`, books on
  edges at `v` have total page count `Σ_{u∈N(v)} pages(v,u)`
  `= 2·e(N(v)) ≤ d(v)·bk`. Averaging over `N(v)` alone loses books
  not incident to `v`, so the full closure uses the classical
  triangle count over all edges:
  `S₁ = Σ_{dir. edges} pages`, `Q = Σ_{dir. edges} eq(x,y)` with
  `eq(x,y) = #{w : G x w ↔ G y w}`, `U = Σ pages·eq`, `D = Σd²`;
  `Q + 2D = 2ne + 2S₁` (`eqSum_add_two_mul_deg_sq`),
  `n·S₁ ≤ 3U` (`length_mul_pageSum_le`, pigeonhole on adjacency
  bits to a triangle), `U ≤ bk·Q`, `S₁ ≤ 2·bk·e`, Cauchy, and
  `bk > 0` from the #423 counting core `Σd² ≤ e(n+bk)`
  (copied in, same encoding).

- **`edwards_stability` / `edwards_stability_bounds` /
  `edwards_equality_structure`**: exact deficit accounting. With
  slacks `A = 3U − nS₁` (triangle-agreement excess,
  `triangleExcess_add`), `B = bk·Q − U`, `C = 2·bk·e − S₁` (page
  deficit, `pageDeficitSum_add`), `P = nD − 4e²` (Cauchy slack, half
  the degree variance, `degreeVariance_add`), `k = 6·bk − n > 0` and
  deficit `Δ = n² + 3n·bk − 6e`:
  **`4·bk·e·Δ = 6·bk·P + n·(A + 3B + kC)`**.
  Hence near-equality forces near-regularity, near-constant pages
  and near-1-or-2 triangle hits quantitatively, and **equality
  (`Δ = 0`, e.g. at every `c_s`, `s ≥ 5`) forces**: regular; every
  edge has exactly `bk` pages; every vertex is adjacent to exactly
  one or two vertices of every triangle (never all three, never
  none). Necessary conditions only — full classification OPEN.
- **`complete3Partite222_equality` (FALSIFIER)**: `K_{2,2,2}`
  (`n=6, e=12, bk=2`, kernel `decide`) meets `4e > n²` with equality
  in Edwards but is not an `H_{s,t}` (`s > 3`); the family
  `K_{t,t,t}` (`c = 1/3`, `complete3Partite_arithmetic`) is a second
  equality family beyond `H_{s,t}`.

Encoding reuses #423 (`research/erdos-80-counting/Counting.lean`)
verbatim: adjacency `G : V → V → Prop`, symmetric; `deg`/`pages`
over an explicit list `L`; handshaking `2e = Σd` as interface
hypothesis. Irreflexivity is not needed. Zero sorry/admit,
warning-fatal, axioms ⊆ {propext, Classical.choice, Quot.sound}
(falsifier: propext only).

## Controls

`controls.py` (explicit raises, passes under `python3 -O`):
positive exhaustive over **all graphs on n ≤ 6** (33,868 graphs,
5,128 under the hypothesis `4e > n²`), checking the `Q` identity,
`3U ≥ nS₁`, `U ≤ bk·Q`, `S₁ ≤ 2·bk·e`, neighbourhood counts, and
conditional Edwards, the signed stability identity
`4·bk·e·Δ = 6·bk·P + n·(A + 3B + kC)` with `A` recomputed as
triangle-agreement excess, `C` as page deficit, `2P` as degree
variance, stability bounds and equality structure (regular,
constant pages, 1-or-2 triangle hits) on every graph; `H_{s,t}`
(s=4..7, t=1..3) and `K_{t,t,t}` (t=1..4) equality families;
`K_n`, empty, star (Δ=n−1, bk=0), bipartite, bipartite+edge (book
jumps to n/2); falsifiers `K_{7,8}` and `K_{2,3}` (unconditional
Edwards), `bk−1` on `H_{s,t}` s≥5, `U ≤ (bk−1)Q` on `K_n`, wrong
coefficient `2B` in the stability identity, `K_{2,2,2}` not
`H_{s,t}`; boundary `H_{4,1}` (`4e = n²`, `k = 0`, deficit 0, jump
fails — hypothesis sharp); 400 seeded random graphs.
Total 34,402 graphs, 5,251 under hypothesis, 35 equality graphs
under hypothesis, all with the forced structure.

Replay: `bash check.sh` (checker both modes + Lean + axiom audit).

## Equality classification, next layer (`Equality.lean`)

Taking the equality structure above as interface hypotheses (plus
irreflexivity), with `d` the common degree and `a := d - 2·bk`:

- **`triangle_only_add`**: vertices adjacent to one vertex of a
  triangle but neither other number exactly `a`; so `2·bk ≤ d`.
- **`equality_params`**: `d = a + 2·bk`, `n = 3·(a + bk)`,
  `a < bk`, and **`a` is even** — `a = 1` is impossible (no
  equality graph has `d = 2·bk + 1`); first positive case `a = 2`
  (`H_{s,1}`). Parity: non-edges between `N(v)` and its complement
  count to `d·a` from the `N(v)` side (each neighbour has exactly
  `a` common non-neighbours with `v`, `nonPages_eq`) and to the
  complement-internal degree sum (even) from the other side.
- **`nonPages_eq`**: every edge has exactly `a` common
  non-neighbours.
- **`a_zero_classification`**: `a = 0` forces non-adjacency to be
  an equivalence relation with classes of size `bk`, every vertex
  non-adjacent to exactly one vertex of any fixed triangle,
  `n = 3·bk` — the graph is `K_{bk,bk,bk}`. The `c = 1/3`
  endpoint is fully classified.
- **`small_n_params`**: `n ≤ 15` forces `a = 0` or
  `(n, a, bk) = (15, 2, 3)` (the `H_{5,1}` parameters).

- **Six-part triangle partition** (`common_nbr_independent`,
  `pairCount_eq`, `pair_part_independent`, `nbr_only_eq`,
  `only_vertex_adj_pair`, `nbr_other_only_eq`,
  `a_two_triangle_partition`): fixing a triangle, vertices split
  into only-parts (size `a` each) and pair-parts (size `bk` each);
  book pages form an independent set, so pair parts are
  independent; a pair-`yz` vertex is adjacent to **all** `a`
  only-`x` vertices (complete bipartite only↔pair, as in
  `H_{s,t}` — proof: neighbours of a pair vertex split into
  only-`x` neighbours plus `pages v y + pages v z = 2·bk`, the
  triple-overlap term vanishing by pair independence); an only-`x`
  vertex has exactly `a` neighbours in the other two only parts.
  For `a = 2`: only parts have exactly 2 vertices, `bk > 2`,
  complete bipartite only-`x`↔pair-`yz`, exactly 2 other-only
  neighbours — the `H_{bk+2,1}` shape, not yet the classification.

Controls (`equality_controls.py`, explicit raises, `python3 -O`):
`H_{s,t}` (s=5..8, t=1..3, `a=2t`) and `K_{t,t,t}` (t=1..5,
`a=0`) full conclusion checks; exhaustive all graphs `n ≤ 6`
(16 equality graphs, all `a=0`); backtracking exhaustion: no
`a=1` graph at `(n,d,bk)=(9,5,2)` or `(15,9,4)`, `a=0` exists at
`n=6,9,12`, `a=2` exists at `(15,8,3)`; falsifiers/boundary:
`H_{4,1}` (`a=bk` at `4e=n²`, jump essential), Petersen (`a=3`
odd, parameter equation fails), complement Petersen (`a=0`
arithmetic but common non-neighbours `=1`, non-adjacency not
transitive), toggled `H_{5,1}` (irregular, equality broken); partition checks
(six parts, pair independence, complete bipartite only↔pair,
other-only count `= a`, pages independent) on every triangle of
every equality graph above; falsifier: deleting one
only-`x`↔pair-`yz` edge in `H_{5,1}` breaks complete
bipartiteness; boundary `H_{4,1}` (`a = bk = 2`, so `bk > 2` is
exactly the strict jump).

## The `a = 2` non-edge layer (`A2.lean`)

For a non-edge `vu` in the `a = 2` case (`d = 2·bk + 2`,
`n = 3·bk + 6`), let `λ = pages v u` be the common-neighbour
count. In `H_{bk+2,1}` the only values are `λ = bk + 1` (same
column) and `λ = 2·bk` (same row). Taking the equality structure
as interface hypotheses (plus irreflexivity and `L.Nodup`):

- **`a2_nonedge_lambda_bounds`** (`bk > 0`): `bk + 1 ≤ λ ≤ 2·bk + 2`.
- **`a2_intermediate_excluded`** (`bk ≥ 6`): `λ ≤ bk + 2` or
  `2·bk ≤ λ` — intermediate counts `bk + 3 ≤ λ ≤ 2·bk - 1`
  never occur.

Proof: partition by adjacency to `v, u` into `A = N(v)\N(u)`,
`B = N(u)\N(v)`, `C = N(v)∩N(u)` (size `λ`), `D` = neither
(size `k = λ - bk`), `|A| = |B| = r = bk + 2 - k`. Triangle-hit
makes `A, B` independent, so each `a ∈ A` has exactly `bk`
neighbours in `C` and `bk + 1` in `B ∪ D` (symmetrically `B`);
`A`--`C` counting gives `r ≤ λ`. Edges from `D` to `A, B, C`
are forced to at least `2r(bk+1-r) + (λ-r)·bk` in total
(`A`--`B ≤ r²`), but the degree sum over `D` is `k(2bk+2)`;
for `3 ≤ k ≤ bk - 1`, `bk ≥ 6` this contradicts itself
(deficit `(k-1)(bk+1-k) - (bk+1) > 0`).

Controls (`a2_controls.py`, explicit raises, `python3 -O`):
`H_{s,1}` (s=5..10) full partition mechanism on every non-edge,
`λ` values exactly `{bk+1, 2bk}`, local distribution
`[bk+1, bk+1, 2bk ×(bk+1)]`; arithmetic core bk=6..30;
boundary bk=5, k=3 arithmetic equality (so `bk ≥ 6` is essential
to this step) and residual k=2 / k=bk allowed; falsifiers:
`C₆` (bk=0, opposite `λ=0`, so `bk > 0` is essential for the
bounds), `H_{s,2}` (a=4) and `K_{t,t,t}` (a=0) fail the
`d = 2bk+2` hypothesis, toggled `H_{8,1}` irregular/pages broken.

Residual of that step: `λ = bk + 2` (k=2), `λ ∈ {2bk+1, 2bk+2}`
(r ∈ {1, 0}, near-twins), and `bk ≤ 5`.

- **`a2_intermediate_excluded_small`** (`bk ∈ {4, 5}`) and
  **`a2_intermediate_excluded_of_ge_four`** (`bk ≥ 4`): the
  `D`-count is exactly tight at `bk = 5` (`λ ∈ {8, 9}`) and
  short by one at `bk = 4` (`λ = 7`), so the small cases use
  the `C`-cover inequality: `N_C(a)` is independent for `a ∈ A`,
  hence `M_a = C \ N_C(a)` covers the graph on `C`, and summing
  over `a ∈ A` with `t_c = deg_A(c) = deg_B(c)` gives
  `Σ_c t_c² ≥ r·bk·(r-1)`. At `bk = 5, λ = 8`: `Σt_c² ≥ 60`
  but `2 ≤ t_c ≤ 4`, `Σt_c = 20` forces `Σt_c² ≤ 56`. At
  `bk = 5, λ = 9`: `Σt_c² ≥ 30` and
  `Σ_{x∈D} deg_A(x)deg_B(x) ≥ 18` contradict the `A`--`B` page
  sum `45`. At `bk = 4, λ = 7`: the `D`-count forces
  `cross(A,B) ∈ {8, 9}`; `9` gives a `D`-edge with at least
  five common neighbours against `pages = 4`; `8` is an
  equality case (`Σt_c² = 24`, `Σα_xβ_x = 15`, page sum `39`)
  killed at the unique missing `A`--`B` pair, which forces
  `α_x = β_x` on `D` but `Σα_x² ≥ 17 > 15`. Controls
  (`a2_small_controls.py`, `python3 -O`): `H_{6,1}`/`H_{7,1}`
  full partition, cover and dichotomy mechanism on every
  non-edge; arithmetic cores above; boundary `bk = 3`
  (`2bk = bk+3`, low-independence step fails); falsifiers
  `λ = 7 ∉ H_{6,1}`, `λ = 8, 9 ∉ H_{7,1}`, `H_{6,2}` (a=4),
  toggled `H_{6,1}`.

- **`a2_lambda_dichotomy`** (`bk ≥ 4`): `λ ∈ {bk+1, 2bk}` exactly
  — `λ = bk + 2` and `λ ∈ {2bk+1, 2bk+2}` never occur — and the
  local distribution over `R_v` is exactly two vertices at
  `bk + 1` and `bk + 1` at `2bk`, as in `H_{bk+2,1}`. Proof:
  `Σ_{u∈R_v} λ_u = 2(bk+1)²` (each `x ∈ N(v)` has `bk + 1`
  neighbours in `R_v`); low vertices (`λ ≤ bk+2`) form an
  independent set in `R_v` (adjacent lows have disjoint
  `R_v`-neighbourhoods since `R_v` is triangle-free, but each has
  `deg_{R_v} ≥ bk` and `2bk > bk+3 = |R_v|`), so with `s` lows,
  `s·bk ≤ cross(low,R_v) ≤ cross(high,R_v)`, `2·cross(low,R_v) ≤
  cross(R_v,R_v) = 4bk+4`, hence `s ≤ 2`; the sum lower bound
  `s(bk+1) + (bk+3-s)·2bk ≤ 2(bk+1)²` forces `s ≥ 2`; tightness
  gives the exact values. Controls
  (`a2_dichotomy_controls.py`, `python3 -O`): `H_{s,1}` s=8..12
  full mechanism at every vertex, arithmetic bk=6..60 (only s=2
  feasible; s=3 fits the sum alone, so independence is essential),
  bk=5 conclusion/proof-route boundary, bk=3 tightness boundary,
  toggle/`H_{s,2}`/`K_{t,t,t}`/triangle-hit falsifiers.

- **`a2_lambda_ne_two_bk_add_one`** (`bk ≥ 2`): the near-twin
  value `λ = 2bk + 1` never occurs. Here `r = |A| = |B| = 1`,
  `A = {a}`, `B = {b}`, `|D| = bk + 1`; `pages a u = bk + ind(G a b)`
  and the lower bound `bk + 1` force the edge `ab`, but then
  `pages a b ≥ bk + (bk - 1) = 2bk - 1 > bk` (`bk` common neighbours
  in `C` since `deg_A = deg_B` on `C` with `A, B` singletons, at
  least `bk - 1` in `D` since each of `a, b` has `bk` neighbours in
  the `(bk + 1)`-set `D`). Corollaries: **`a2_bk_two_lambda`**
  (`bk = 2`: `λ ∈ {3, 4, 6}`, `5` excluded) and
  **`a2_bk_three_lambda`** (`bk = 3`: `λ ∈ {4, 5, 6, 8}`, `7`
  excluded). Boundary `bk = 1` is exactly tight (`2bk - 1 = bk`),
  so `λ = 3` there is not excluded by this argument. Controls
  (`a2_bk3_controls.py`, `python3 -O`): `H_{4,1}`/`H_{5,1}`
  dichotomy values, arithmetic core `bk = 2..60`, `bk = 1`
  boundary, residual-set checks, `H_{5,2}`/toggle/`λ = 7`
  falsifiers. Computational note (not Lean): a partition-fixed
  z3 search (2026-12-23) returned UNSAT for every remaining bad
  value (`bk = 1, λ ∈ {3, 4}`; `bk = 2, λ = 6`; `bk = 3,
  λ ∈ {5, 8}`), so the dichotomy is expected to hold for
  `bk ≤ 3` too, but those values are not yet excluded in Lean.

## Residual / next flip

Wall: Erdős 80 growth for general `c` remains OPEN, and full
equality classification remains OPEN for even `a ≥ 2`, `a < bk`:
whether `a = 2` forces `H_{bk+2,1}` (and general even `a = 2t`
forces the blow-up `H_{s,t}`), plus edit-distance stability, is
the next flip — now reduced to the remaining adjacencies in the
six-part partition (only-internal edges, pair-`yz` to
only-`y`/`z` split, pair-to-pair completeness) and, in the
non-edge layer, to `bk = 1, λ ∈ {3, 4}`, `bk = 2, λ = 6`,
`bk = 3, λ ∈ {5, 8}` (computationally UNSAT, not yet Lean) and
the row/column assembly from the `bk ≥ 4` dichotomy
`λ ∈ {bk+1, 2bk}` — not a stronger
general lower bound (none exists
at `c_s`, by #421). The `a = 0` endpoint (`K_{t,t,t}`) is now
classified, and `a` odd is excluded.
