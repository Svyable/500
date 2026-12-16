# Erdős #709 — four-projection upper-bound core

**Label: THEOREM (transport/formalization of donor argument), no novelty claim.**

## Statement match (FC main `e7cc25e`)

FormalConjectures `FormalConjectures/ErdosProblems/709.lean` defines
`window`, `HasDistinctMultiples`, `Works n k` (integer multiplier: every
`n`-set `A ⊆ [2,∞)` with max `M`, every start, distinct multiples in a block
of length `k*M`), `IsAdmissible`, `f n = sInf {c | IsAdmissible n c}`, with
`erdos_709.answer := sorry`, main theorem `f =Θ[atTop] answer` research open,
and variants `ersu_lower`, `ersu_upper` (`f =O n^(1/2)`), `van_doorn_lower`
all sorry. This package restates `window`/`HasDistinctMultiples`/`Works`
verbatim in shape and proves the integer-multiplier core

```
works_of_pow_le : n ^ 3 ≤ k ^ 7 → Works n (7 * k)
```

i.e. the `k = ⌈n^(3/7)⌉` instance is the `f(n) ≤ 7⌈n^(3/7)⌉ ≤ 14 n^(3/7)`
bound. The rounding/`sInf`/`IsAdmissible` bridge to `f` itself and the
`f =O n^(3/7)` variant statement are **not** formalized here (exact residual);
the asymptotic order between `log n` and `n^(3/7)` remains open.

## Proof (donor argument, independently formalized)

Star Fleet Math bundle (14 Jul 2026, per erdosproblemaday wave 7h report,
which reconstructed and hand-checked it; bundle Lean claimed standard axioms,
**not independently rebuilt in this lane** — donor archive not downloaded).
No donor code copied; formalized from the lemma interfaces:

1. `four_projection`: `a - b` injective on `G`, four images `a, b, a+b, a+2b`
   each `≤ R` ⇒ `|G|^4 ≤ R^7` (two fiber-pair Cauchy steps + injection
   `T ↪ (a+b)(G) × (a+b)(G) × b(G)`).
2. `one_block`: first multiple `p_d` in a `7M`-block, `a(d)=p_d`,
   `b(d)=p_d+6d`, projections land in `2(p_d+3d)`, `3(p_d+4d)` ⇒
   `|S|^4 ≤ |Γ_{7M}(S)|^7`.
3. `works_of_pow_le`: `k` disjoint `7M`-blocks, `m^3 ≤ k^7` and
   `m^4 ≤ r_j^7` give `m ≤ k·r_j`, sum over blocks, Hall's theorem.

This beats the Erdős–Surányi 1959 `O(√n)` exponent (`3/7 < 1/2`); priority
for the bound is the donor's, not ours.

## QA

- Lean v4.36.0, Mathlib `fc4f59e`, `-DwarningAsError=true`, zero
  sorry/admit/native_decide; `#print axioms` for `four_projection`,
  `one_block`, `works_of_pow_le` = `[propext, Classical.choice, Quot.sound]`.
- Controls in-file: boundary `works_one_seven`; falsifier
  `four_projection_needs_inj` (dropping `a-b` injectivity: `16 ≰ 1`).
- `check_709.py` (stdlib, also under `python3 -O`): 161,017 exhaustive
  small four-projection instances, boundary/aggregation arithmetic,
  one-block concrete sets, falsifier.
- Exact-head CI: `.github/workflows/erdos709-bound.yml`.

No upstream FC PR, Palomar submit, or external message taken (Sven's clicks).
Palomar registration of the donor result: unconfirmed in this lane.
