# 007 — abc Wronskian squeeze: lattice cancellation + deficit accounting

**Verdict:** novel conditional mechanism, Lean-PURE. **No abc claim** —
nothing here bounds coprime `A + B = C` unconditionally, and Alpöge abc
remains CLAIM (definition unpublished, statements only). ProofAtlas
rank-7 lane, Sven Dec 12. Fresh folder; flagged `~/workspace/500`
clone untouched.

## Mechanism (what is new vs the single-derivation bridge)

The classical candidates split Mason–Stothers' hypotheses: arithmetic
derivative = small `|W|`, fails full defect divisibility / can vanish;
Buium `δ_p` = exact divisibility, huge `|W|`. Three exact mechanisms
operate on the pair, not on either alone:

1. **Deficit accounting** (`partial_deficit_squeeze`): if
   `defect = d·e` and only `d ∣ L`, `0 < L ≤ A·B·K`, then
   `C ≤ rad·K·e`. Partial divisibility pays with penalty exactly `e`;
   full squeeze is `e = 1`; sharp (`squeeze_sharp`, equality attained);
   contrapositive gate `no_squeeze_of_lt` refutes sub-threshold objects.
2. **Lattice cancellation** (`squeeze_of_lattice`,
   `defect_dvd_mul_of_split`, `defect_dvd_gcd`,
   `combo_ne_zero_of_resonance_break`): the squeeze object can be any
   combination `L = u·W₁ + v·W₂`. A multiplier multiple of the deficit
   `e` kills the residue (`d ∣ W, e ∣ u ⇒ defect ∣ u·W`); a
   huge-but-divisible second Wronskian can cancel the size that
   multiplier creates; resonance `W₁ = 0` is codimension-one in
   coefficient space, broken by any `v ≠ 0` with `W₂ ≠ 0`.
3. **No free lunch** (`scaling_cost`, `combo_can_vanish`): multiplier
   `m` scales size by exactly `m`; cancellation can overshoot to
   `L = 0`, which is divisible, tiny, and squeezes nothing. `L ≠ 0`
   and the `K` cost are independent obligations.

**Concrete rescue `(4,5,9)`:** defect `6`, arithmetic `W₁ = −16`
(`6 ∤ 16`), `δ₃` `W₂ = −60` (`6 ∣ 60`, needs `K = 3`), but
`−3W₁ + W₂ = −12`: `6 ∣ 12`, `12 ≤ A·B·1`, so `K = 1` — strictly
better than either input (`control_lattice_rescue`,
`control_squeeze_fires`).

**Rarity is the residual:** checker census `C ≤ 300`, 27,396 coprime
triples, 6,556 where arithmetic fails full divisibility — small-coefficient
(`|u| ≤ 5, |v| ≤ 2`) lattice rescue at `K ≤ 1` occurs only for
`(4,5,9)` and swap. So fixed small coefficients do not uniformize;
the flip lemma for any real squeeze object is: exhibit, for every
coprime triple, coefficients/derivations with `L ≠ 0`, `defect ∣ L`,
`|L| ≤ A·B·K`, `K = o(C)` — with coefficient growth priced into `K`
by `scaling_cost`. That existence statement is **open**; this folder
proves only that *if* it holds, the squeeze fires, and exactly what
partial versions cost.

## Certification

Core-only Lean 4.36.0, no Mathlib, no imports beyond core.

```sh
export PATH="$HOME/.elan/bin:$PATH"
lean -DwarningAsError=true WronskianSqueeze.lean   # exit 0
python3 check_squeeze.py && python3 -O check_squeeze.py
```

Zero `sorry`; `#print axioms` for all 13 audited theorems ⊆
`{propext, Quot.sound}` (standard axioms only; `Classical.choice`
unused). Checker controls: positive `(4,5,9)` rescue recomputed from
factorisation, negative (each input alone fails; zero combo),
boundary (deficit split `6 = 2·3`, sharpness equality), rarity census.
Guards are explicit raises, so `python3 -O` cannot strip them.

## Files

- `WronskianSqueeze.lean` — mechanism + controls + axiom audit
- `check_squeeze.py` — exact-arithmetic checker / census
- `lean-toolchain` — `leanprover/lean4:v4.36.0`
- `README.md` — this file
