# Erdős #539 — matching logarithmic upper bound in Lean

**THEOREM.** For every `n ≥ 3`,

    h(n) ≤ √n · exp(9·√(log n)),

where `h(n)` is the literal zero-inclusive Formal Conjectures cofactor
threshold: the largest `m` such that every `n`-element set `A` of
nonnegative integers has at least `m` distinct cofactors `a / gcd(a, b)`
(`a, b ∈ A`, natural-number division). The endpoint is
`Erdos539Upper.erdos539_sqrtlog_upper_9` in `Upper.lean`, with the
existential form `erdos539_sqrtlog_upper_exists`.

Together with a lower bound of the same shape `√n · exp(c·√(log n))`
(e.g. the `c = 1/64` bound in PR #432, sharpening Nistal's coefficient),
this pins `log (h(n) / √n) = Θ(√(log n))`. **The exact order of `h(n)`
— up to constant factors, and the best constant in the exponent —
remains open.** This is not a solution of Erdős #539.

**Tightening (`Tighten.lean`).** The constant `9` above is deliberately
crude.  Sharpening the base counts (`|posDiff| ≤ 3W² + 2`,
`|diffSet| ≤ 4W³`), the gadget coefficient (`32^t → 8^t`), the depth
(`3t ≤ √(log n) < 6t`), and the scale (exact
`W = ⌈exp((log n + t)/(4t - 1))⌉`, ceiling loss `exp(1/10)`) gives

    h(n) ≤ √n · exp((7/5)·√(log n))   eventually,

endpoint `Erdos539Upper.erdos539_sqrtlog_upper_seven_fifths_eventually`,
with the `3/2` corollary
`erdos539_sqrtlog_upper_three_halves_eventually`.  The eventual
constant gap against the `c = 1/64` lower bound is `[1/64, 7/5]`.

## Attribution

The construction is Schmitt et al.'s (ProofCouncil,
[arXiv:2607.09474](https://arxiv.org/abs/2607.09474), Appendix A): the
two-dimensional antidiagonal strip plus iterated separated suspension.
Their paper proves `h(n) ≤ √n · exp(C·√(log n))` informally and notes
the displayed bound was not part of their Lean formalization. The
contribution here is a self-contained Lean formalization with the
explicit constant `C = 9`. No novelty or priority is claimed for the
construction or the bound. Earlier landmarks: Erdős–Szemerédi (lower
bound), Freiman–Lev via Granville–Roesler (`n^{2/3}` upper bound),
Holzman–Lev–Pinchasi (fixed-dimensional bounds).

## Proof spine

Work in the positive-projection formulation: for a finite set `F` of
integer vectors, `posDiff F = {(x − y)⁺}` and `diffSet F = {x − y}`.

- **Base strip** (`Bounds.lean`): `{(i, j) : 0 ≤ i, j ≤ W²,
  W² ≤ i + j ≤ W² + W − 1}` has `≥ W³/2` points, `≤ 3W² + 2` positive
  differences (axis segments plus the triangle `a + b ≤ W − 1`), and
  `≤ (2W² + 1)(2W − 1) ≤ 4W³` ordinary differences.
- **Separated suspension** (`Gadget.lean`): from `F ⊆ ℤ^ι` and level
  count `K`, form `{(j, x + jM·1, y − jM·1) : j < K, x, y ∈ F}` with
  `M` exceeding every coordinate difference. Size multiplies to
  `K·|F|²`; positive differences are at most
  `|posDiff F|² + 2(K−1)·|diffSet F|` — at equal levels a pair of
  positive differences, at unequal levels separation kills one whole
  block, leaving an ordinary difference. Ordinary differences are at
  most `(2K−1)·|diffSet F|²`.
- **Iteration**: after `s` suspensions at level count `W` (writing
  `t = 2^s`), `|F| ≥ (1/2)^t · W^{4t−1}`,
  `|posDiff F| ≤ (1/2)·32^t · W^{2t}`,
  `|diffSet F| ≤ (1/2)·32^t · W^{4t−1}` (`gadget_bounds`, all `W ≥ 1`),
  and with the sharper base counts
  `|posDiff F| ≤ (1/2)·8^t · W^{2t}`,
  `|diffSet F| ≤ (1/2)·8^t · W^{4t−1}` (`gadget_bounds_tight`,
  `W ≥ 2`).
- **Bridge** (`Bridge.lean`): assign a distinct prime to each
  coordinate; a shifted vector maps to `∏ pᵢ^{xᵢ+S}`, and the cofactor
  of two images is exactly the image of the positive difference
  (prime-factorization computation). So the gadget gives a set of
  positive integers with no more cofactors than positive differences.
- **Optimization** (`Upper.lean`): take `t = 2^s` with
  `t ≤ √(log n) < 2t` and `W = ⌈exp(log n / (4t) + 1)⌉`. Then the
  gadget has at least `n` points and at most
  `exp((log n)/2 + 9√(log n))` positive differences; pass to an
  `n`-element subset.
- **Tightened optimization** (`Tighten.lean`): take `t = 2^s` with
  `3t ≤ √(log n) < 6t` and `W = ⌈exp((log n + t)/(4t − 1))⌉` for
  `log n ≥ 144`.  The size constraint is met exactly (up to
  `log 2 ≤ 1`), the ceiling costs `exp(1/10)`, `log 8 ≤ 21/10`, and
  the scalar excess `23t/10 + 2t(log n + t)/(4t − 1) ≤ (log n)/2 +
  (7/5)√(log n)` (`scalar_tight`).

## Verification

- Lean 4.36.0 / Mathlib v4.36.0 (pinned in `lean-toolchain` /
  `lakefile.toml`).
- `Gadget.lean`, `Bounds.lean`, `Bridge.lean`, `Upper.lean`,
  `Tighten.lean`, `Controls.lean` each compile with
  `-DwarningAsError=true`, exit 0, zero
  `sorry`/`admit`/`native_decide`/custom axioms; the endpoints
  depend only on `propext`, `Classical.choice`, `Quot.sound`
  (`#print axioms` in `Upper.lean` / `Tighten.lean` / `Controls.lean`).
- `check_controls.py`: independent finite controls — exact base and
  suspension counts at small scales, a falsifier showing the separation
  hypothesis is load-bearing (`M = 1` breaks the suspension bound at
  `W = 2`), boundary cases (`W = 1`, `log n = 1`, `log n = 144`), the
  `C = 9` scalar chain on a grid (including that the same chain with
  `C = 5` fails), the tightened base/gadget counts (including that
  `|posDiff| ≤ 2W²` fails at `W = 3`), and the `C = 7/5` scalar chain
  on a grid (including that the same chain with `C = 1` fails at
  `log n = 144`). Run under both `python3` and `python3 -O`.
- CI: `.github/workflows/erdos-539-matching-upper.yml` (exact-head
  check, cache, per-file warning-fatal compile, axiom audit, controls).

AI-assisted. No Palomar submission or upstream Formal Conjectures
change is made or implied.
