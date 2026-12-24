# Erdős 80 — the degree-sequence counting core

**Verdict: THEOREM (classical formalization) + FALSIFIER (Edwards
does not follow from this core alone).** Erdős 80 growth remains
OPEN; nothing here is new mathematics or a submission-ready
resolution. Classical credit: Edwards / Khadzhiivanov–Nikiforov
circle, as recorded by Bollobás–Nikiforov, *Books in graphs*,
arXiv:math/0405080. No priority claim.

## What is proved

For a finite simple graph with `n` vertices, `e` edges, degrees
`d(v)`, and booksize `bk = max` over edges `uv` of `|N(u) ∩ N(v)|`:

- `counting_core`: **`Σ_v d(v)² ≤ e·(n + bk)`**, via
  `deg_add_le` (`d(x)+d(y) ≤ n + |N(x)∩N(y)|`, the union bound) and
  `two_mul_sum_deg_sq` (`2Σd² = Σ_{directed edges} (d(source)+d(target))`,
  i.e. `Σd² = Σ_{edges uv} (d(u)+d(v))`). Equality for complete
  graphs and the empty graph; strict on `H_{s,t}`
  (`research/erdos-80-hst`, #421), so this is not the tight step
  at `c_s`.
- `weak_lower_bound`: with Cauchy (`cauchy`, `(Σd)² ≤ nΣd²`) and
  handshaking `2e = Σd`: **`4e ≤ n·(n + bk)`**, i.e. `bk ≥ 4e/n − n`.
- `edwards_not_from_weak` (**FALSIFIER**): the weak bound does not
  imply the Edwards bound `bk ≥ 2e/n − n/3` (cross-multiplied
  `6e ≤ n² + 3n·bk`). Witness `n = 15, e = 60, bk = 1` — the
  `H_{5,1}` density `c = 4/15` — satisfies `4e = n(n+bk)` yet
  Edwards demands `bk ≥ 3`. So CORE + Cauchy cannot close the
  matching lower bound for #421; the full Edwards /
  Khadzhiivanov–Nikiforov argument needs a further counting step
  (max-degree neighbourhood counting). That is the exact wall /
  next flip.

Encoding matches the repo's graph language
(`research/erdos-600/Packing.lean`, #316): adjacency
`G : V → V → Prop`, symmetric; pages of `xy` are common neighbours
`G x z ∧ G y z` (their `Page`). Vertices are counted over an
explicit list `L` (duplicate-free covering `V` for the usual
reading; the inequalities hold for any `L`). Handshaking `2e = Σd`
is an explicit interface hypothesis. Irreflexivity is not needed,
only symmetry. Lean 4.36.0, core only, no Mathlib, zero sorry,
warning-fatal, axioms ⊆ {propext, Classical.choice, Quot.sound}.

## Controls

`controls.py` (passes under `python3 -O`, explicit raises):
positive exhaustive over **all graphs on n ≤ 6** (33,868 graphs),
`K_n` equality (n = 2..12), structured families, `H_{s,t}`
(s = 4..7, t = 1..3, CORE strict), 300 seeded random graphs;
falsifiers `bk−1` (fails for `K_n`), min-pages in place of `bk`
(fails), and the arithmetic Edwards witness above; boundaries
n = 0/1, e = 0, single edge (equality, bk = 0).

Replay: `bash check.sh` (checker + Lean + axiom audit).

## Residual / next flip

Wall: full lower bound `bk ≥ 2e/n − n/3` for all eligible graphs
(Edwards / Khadzhiivanov–Nikiforov, Bollobás–Nikiforov Theorem 1 /
Corollary 2) is still not in Lean; this PR lands its counting core
and proves the core alone is insufficient. Next flip: formalize
the max-degree neighbourhood count (edges inside `N(v)` bounded
via pages of edges `vu`, plus the cross/outside counts) on top of
this encoding, closing equality `f_{c_s}(3st) = (s−2)t` against
#421. Palomar registration is Sven's click.
