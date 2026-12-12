# 007 flip — exact multiplier + height dichotomy + overshoot wall

**Verdict:** exact obstruction advancing the flip, Lean-PURE.
**No abc claim** — nothing bounds coprime `A + B = C` unconditionally;
Alpöge abc remains CLAIM (definition unpublished, statements only).
Continuation of `WronskianSqueeze.lean` (deficit accounting pays exact
penalty `e`, lattice rescue `(4,5,9)` at `K = 1`).

## What is new

Backwards from the flip (`L = u·W₁ + v·W₂ ≠ 0`, `defect ∣ L`,
`|L| ≤ A·B·K`, `K = o(C)`, `defect ∣ W₂`): divisibility is one
congruence, smallness one archimedean ball. Both prices are now exact:

1. **Exact minimal multiplier** (`dvd_mul_iff_of_split`,
   `multiplier_sharp`, `e'_dvd_e_of_partial`): with
   `e' = defect / gcd(defect, |W₁|)`, `defect ∣ u·W₁ ⟺ e' ∣ u`.
   Necessity is new (previous lane: sufficiency for coarser `e`);
   `e' ∣ e`, so exact penalty is `e'`, never worse, sometimes better.
2. **Height dichotomy** (`combo_multiplier_dvd`, `height_of_ne_zero`):
   any defect-divisible combination has `e' ∣ u` — the already-divisible
   `W₂` term cannot repair the congruence. So `u = 0` or `|u| ≥ e'`.
3. **Overshoot wall** (`overshoot`, `small_combo_classification`,
   `no_cancellation_of_bounded_height`, `cancellation_mandatory`):
   small defect-divisible `L ≠ 0` pays `e'` in size (`v = 0`,
   `|L| ≥ e'·|W₁|`), or pays height `|u| ≥ (|W₂| − M)/|W₁|` to cancel
   (`v ≠ 0` ⇒ `|W₂| ≤ M + |u|·|W₁|`), or is a multiple of `W₂` alone.
   No fourth option for this two-generator lattice: a real squeeze
   object must change the lattice (new derivation/geometry), not tune
   coefficients. Bounded-coefficient templates are killed wherever
   `M + U·|W₁| < |W₂|`.

## Controls / census (computational, finite)

- Positive `(4,5,9)`: `e' = 3`, rescue `u = −3` saturates height;
  overshoot `60 ≤ 20 + 48` near-tight. Multipliers `±1, ±2` fail at
  every `v` (Lean, universally quantified).
- Falsifier `(1,7,8)`: `e' = 4 = defect`, `W₁ = 1`, `W₂ = −112`;
  `u ∈ {1,2,3}` fails at every `v` (Lean); `K = 1` cancellation needs
  `|u| ≥ 105`.
- Scale `(1023,1,1024)`: `e' = 512 = C/2` — height floor is not bounded
  by any constant shape.
- Census `C ≤ 2000`, 1,216,586 coprime triples: `e' > 1` on 281,186;
  max `e' = 512`; overshoot height `≤ 5` at `K = 1` on only
  10 / 861,078 triples with `W₁ ≠ 0, defect > 1` — rarity of the
  `(4,5,9)` rescue is forced by the wall, not accidental.
  Multiplier iff checked for `|u| ≤ 10`, `C ≤ 300` (575,316 checks);
  `e' ∣ e = C/rad(C)` and `defect ∣ W₂` on all triples.

## Residual flip (exact wall)

Uniform existence of `L` with `K = o(C)` remains **open**. This lane
proves it cannot come from bounded coefficients on the
arithmetic + `δ₃` lattice, and prices both escape routes exactly:
size penalty `e'` (unbounded, up to `C/2` in census) or cancellation
height `(|W₂| − M)/|W₁|` (generic size ratio huge). Next flip must
supply a derivation/geometry where `e'` is small *and* `|W₂|/|W₁|`
is small simultaneously — i.e. change the lattice.

## Certification

Core-only Lean 4.36.0, no Mathlib.

```sh
export PATH="$HOME/.elan/bin:$PATH"
lean -DwarningAsError=true WronskianFlip.lean   # exit 0
python3 check_flip.py && python3 -O check_flip.py
```

Zero `sorry`; `#print axioms` for all 14 theorems ⊆
`{propext, Quot.sound}`. Checker guards are explicit raises
(`python3 -O` cannot strip them): positive / falsifier / boundary /
census controls as above.

Labels: Lean implications + obstruction PURE; census computational;
uniform flip conditional/open. Files: `WronskianFlip.lean`,
`check_flip.py`, `FLIP.md` (this file), `lean-toolchain`.
