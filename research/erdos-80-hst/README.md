# Erdős 80 — the `H_{s,t}` equality family

**Verdict: THEOREM (classical formalization) + FALSIFIER (ε-improvement
at `c_s`).** Erdős 80 growth remains OPEN; nothing here is new
mathematics or a submission-ready resolution.

## Construction (verified from source)

Erdős–Faudree–Rousseau's graph `H_{s,t}`, as recorded in
Bollobás–Nikiforov, *Books in graphs*, arXiv:math/0405080, Example 4:
partition the vertices into `3s` blocks `V_{ij}` (`i ∈ [3]`, `j ∈ [s]`,
`s > 3`) of size `t`; join two vertices iff their rows differ **and**
their columns differ. Then

- `n = 3st`, `e = 3s(s-1)t² = c_s n²` with `c_s = (s-1)/(3s)`;
- every edge lies in exactly `(s-2)t` triangles, so
  `bk(H_{s,t}) = (s-2)t = (2c_s − 1/3)n` **exactly**;
- for `s ≥ 5`, `c_s > 1/4` (`s = 5`: `4/15`; `s = 6`: `5/18`;
  `s = 7`: `2/7`); at `s = 4`, `c_4 = 1/4` exactly (boundary,
  `bk = 2t = n/6`).

Consequences for the above-quarter programme (#316/#400/#405/#410):
any bound `bk ≥ (2c − 1/3 + ε)n` with `ε > 0` is **falsified** at
`c = c_s` for every `s ≥ 5`, and any equality classification of the
above-quarter gain must include `H_{s,t}`. This matches the repo's
`f_c` reading (`research/erdos-600/README.md`: minimum largest book
among graphs with at least `cn²` edges, every edge in a triangle):
`H_{s,t}` is eligible (every edge in a triangle for `s ≥ 3`, `t ≥ 1`)
and attains `f_{c_s}(3st) ≤ (s-2)t`, with equality against the
Edwards / Khadžiivanov–Nikiforov lower bound `bk ≥ 2e/n − n/3`
(Bollobás–Nikiforov Corollary 2) — the lower bound itself is **not**
formalized here.

## What is proved

`Hst.lean` (Lean 4.36.0, core only, no Mathlib, zero sorry,
warning-fatal, axioms ⊆ {propext, Classical.choice, Quot.sound}):

- `book_exact`: pages of any edge form a duplicate-free list of
  length `(s-2)t` containing exactly the common neighbours.
- `edge_in_triangle`: eligibility for `s ≥ 3`, `t ≥ 1`.
- `degree_exact`: `2(s-1)t`-regular; `verts_length`: `n = 3st`.
- `density_identity`, `book_identity`: cross-multiplied exact
  arithmetic `(3s)e = (s-1)n²`, `(3s)·bk = (s-2)n`.
- `above_quarter` (`s ≥ 5`), `quarter_boundary` (`s = 4`).
- `epsilon_falsifier`: demanded book `((s-2)+d)t` exceeds actual
  `(s-2)t` for `d, t ≥ 1`.

`controls.py` (passes under `python3 -O`, explicit raises):
positive `s = 5,6,7`, `t = 1,2,3` exact `Fraction` equality;
falsifiers `c_s + ε` demand and one same-column edge raising `bk`
to `(s-1)t`; boundaries `s = 4` (quarter), `s = 3` (below quarter),
`s = 2` (ineligible, `bk = 0`), `t = 1`.

Replay: `bash check.sh` (checker + Lean + axiom audit).

## Residual / next flip

Wall: the matching lower bound `bk ≥ 2e/n − n/3` for all eligible
graphs (Edwards / Khadžiivanov–Nikiforov, via Bollobás–Nikiforov
Theorem 1) is not in Lean here, so `f_{c_s}(3st) = (s-2)t` is
attainment + classical lower bound, not yet a Lean-closed equality.
Next flip: formalize the degree-sequence counting inequality
`Σd² ≤ e(n + bk)` (the one-lemma core), which closes equality at
every `c_s` and feeds the `c > 1/4` classification.
