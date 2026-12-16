# Sidon profile-conditioned defect — FALSIFIER / EXACT WALL (Dec 15, lane 5)

Label: **FALSIFIER for the profile-conditioning mechanism as formulated;
EXACT WALL identity Lean-certified. NOT SOLVED:** no uniform `ε > 0`
below `2√2/3` is proved or claimed. Erdős #30 remains open; the
`2√2/3` bound is Umaru's, not ours.

## Question (above-Atlas slate lane 5)

Single-kernel coupled defect is tautological (Dec 15 coupled-defect
core: combined defect at a fixed kernel ⟺ `γ` bound). The slate's next
step was *profile conditioning*: subtract the forced ramp
`φ_x = m·|[x,x+L]∩[0,N]|/(N+1)` from extended-window counts
`r_x = |A ∩ [x,x+L]|`, `L = λN^{3/4}`, and test the conditioned defect
`Dcond = q + 2s`, where `q = Σ(r_x-φ_x)²/norm`,
`s = [L(L+1)/2 - ΣC(r_x,2)]/norm`, `norm = L²N^{-1/4}`, plus the
two-kernel compensation: edge-heavy placements (shape statistic
`c = Σ(φ_x-r̄)(r_x-φ_x)/norm < 0` at `λ=1`) should pay slack at `λ=2`.

## Kill criteria and outcome (`profile_defect.py`, `results.json`)

Criteria were fixed after a small exploratory `λ`-scan at `p ≤ 251`
and tested on held-out larger `p` (BC `p=997`, Singer `p=499`) with 48
rotations (placements) per family/scale. Sidon-ness, `S1 = m(L+1)`,
and both defect identities are asserted in-script.

- **K1 (single-kernel): numerically survives, mechanism dead.**
  `min_rotation Dcond` at `λ=1`: BC `0.874 → 1.067` (`p=101 → 997`),
  Singer `0.806 → 1.050` (`p=61 → 499`); at `λ=2`: BC `0.553 → 0.835`,
  Singer `0.498 → 0.804`. No collapse. But see controls: random sets
  of the same size have the same minima, so this is not Sidon content.
- **K2 (two-kernel compensation): numerically survives, not
  Sidon-specific.** `Δ = min_{bottom tercile c₁} s₂ − min s₂` at the
  largest scale: BC `+0.175`, Singer `+0.144`; `corr(c₁,s₂) ≈ −0.90`
  both families. **Control rotations kill the interpretation:**
  random same-`(m,N)` sets give `Δ = +0.140` (BC251 scale) / `+0.134`
  (Singer127 scale), `corr ≈ −0.91/−0.88`, `D1min` `0.998/0.921` vs
  Sidon `0.941/0.900`. Arithmetic-progression controls also match
  (`corr ≈ −0.92`, `D1min` even larger). The compensation is
  placement geometry + the identity below, not Sidon structure.
- **Lag-filled control: rejected, as required.** Greedy lag-filling a
  Sidon set to 100% lag coverage (`d ≤ L`) forces collisions and
  signed slack plunges: BC251 `s = −5.234`, `Dcond = −8.292`
  (`m 251 → 333`); Singer127 `s = −2.335`, `Dcond = −2.922`
  (`m 128 → 159`). Lean `lag_filled_reject` proves the general fact
  quantitatively: all lags filled + one collision of weight `w`
  ⟹ signed slack `≤ −w < 0`.
- **But signed slack ≥ 0 is necessary, not sufficient.** Random
  same-`m` sets pass (`s = +0.409/+0.331`, `Dcond ≈ 1.50/1.34`,
  comparable to Sidon `1.49/1.16`); arithmetic sets pass too
  (`s = +0.689/+0.655`) despite 441k/81k collision pairs. The defect
  measure is not a Sidon detector.
- **Missing-lag fraction separates but has no uniform `η`.**
  `M_L/L` (missing lags `d ≤ L`): Sidon min-over-rotations at `λ=1`
  falls BC `0.067 → 0.020` (`p=101 → 997`), Singer `0.015 → 0.011`,
  vs random `≈ 0.37–0.41` at every scale. Separation is real; a
  uniform lower bound is not — the box-kernel defect dies the same
  uniformity death.

## Exact wall (Lean, `SidonProfileDefect.lean`, exit 0, standard axioms)

For **every** fixed template `φ` (any integer list of matching
length), given the capacity equation `Σr² + 2S = L(L+1) + Σr`:

```
q + 2S  =  L(L+1) + Σr − 2⟨r, φ⟩ + ‖φ‖²        (profile_conditioned_identity)
q + 2S ≥ η  ⟺  2⟨r, φ⟩ ≤ L(L+1) + Σr + ‖φ‖² − η   (defect_ge_iff_inner_le)
```

So the whole fixed-kernel quadratic class — ramp, bins, any fixed
shape — moves the obligation to the linear shape statistic `⟨r, φ⟩`
(weighted mass of `A`) and discharges nothing. Boundary controls in
Lean: `φ = r` collapses the defect to slack alone (`sumSqDiff_self`);
`φ = 0` recovers the single-kernel tautology
(`defect_zero_template`). Lag side: `signedSlack_nonneg_of_le_one`
(Sidon side `≥ 0`), `signedSlack_eq_zero_of_eq_one` (boundary
`{0,1,3}` at `L=3`, signed slack exactly `0`), `lag_filled_reject`
(`≤ −w`), and `decide` controls `{0,1,2,3}` rejected at `−8`,
`{0,1,4}` accepted at `+5`. Fresh sum-form `IsSidon` with
`sidon_diff_inj`; no vacuous-difference lineage.

## Next flip (obligation, not claimed)

Any surviving mechanism must use Sidon input beyond weighted
capacity at fixed kernels — the identity above proves fixed-kernel
quadratic profile functionals cannot. Candidates that are not
covered by the wall: adaptive/`A`-dependent templates, cubic profile
moments, or joint lag-multiplicity statistics across scales that
separate Sidon from random *and* keep a uniform `η` (missing-lag
fraction separates but `η → 0`). Falsifier for any such candidate:
same-`(m,N)` random/AP controls matching its Sidon values, as here.

## Reproduce

```
bash check.sh            # Lean build (warnings as errors) + axiom audit + controls
python3 profile_defect.py  # full computation, writes results.json (~2-3 min, needs numpy)
```

No Palomar/upstream/posting/money/external action. Nothing sent to Tao.
