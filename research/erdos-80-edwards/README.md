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

## Residual / next flip

Wall: Erdős 80 growth for general `c` remains OPEN, and full
equality classification remains OPEN: equality now forces
regular + constant pages + 1-or-2 triangle hits, with at least two
families (`H_{s,t}` at `c_s`, `K_{t,t,t}` at `c = 1/3`); whether
these exhaust equality (and stability in edit distance) is the next
flip, not a stronger general lower bound (none exists at `c_s`, by
#421).
