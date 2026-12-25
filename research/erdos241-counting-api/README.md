# Erdős #241 — counting API

Label: **THEOREM (classical Green 2001 formalization)** + **conditional
White interface**. Green's `(7/2)^(1/3)` bound is proved unconditionally
(`GreenB3IntervalAssembly.green_b3_counting_bound`, §6 assembly landed);
White's `1.5155…` constant is NOT claimed — it is reduced exactly to a
γ-ledger hypothesis at `γ ≥ 0.149272132` (`WhiteGammaAssembly`).

FC statement (live main, research open): `f(N) ~ N^(1/3)` for `B₃`
sets `A ⊆ [1,N]`; generalization `|A| ~ N^(1/r)` open for `r ≥ 3`,
known `r = 2`. Green 2001: `f(N) ≤ ((7/2)^(1/3)+o(1))N^(1/3)`.
White 2024 (published, not ours): `μ₂² ≥ 0.574636066`, giving
`f(N) ≤ ((2/0.574636066)^(1/3)+o(1))N^(1/3)`, cube root `≈1.5154643`
(note `1.515464` itself undershoots; checker verifies exact rationals).

## Proved (`CountingAPI.lean`, exit 0, `-DwarningAsError`, standard axioms)

| Theorem | Statement |
|---|---|
| `IsBr` / `f` | FC-exact definitions |
| `card_le_f`, `exists_maximizer` | extremal API: candidates bounded by `f`, maximizer attained |
| `isBr_of_succ` | padding: `B_{r+1} ⇒ B_r` (nonempty) |
| `choose_le` | `C(m+r-1, r) ≤ rN+1-r` for `B_r` `A⊆[1,N]`, all `r` (stars-and-bars via `Sym`) |
| `cube_le` | `m³ ≤ 18N` for `B₃` |
| `diffCount_le_one_of_isB2` | Sidon energy input: nonzero difference ≤1 ordered representation |
| `white_benchmark_cube`, `white_cube_lt_green` | `2/0.574636066 ≤ 1.5155³ < 7/2` exact |
| `fc_white_of_input` | conditional: FC White variant ≡ `GreenWhiteInput 0.574636066` |
| `not_isB3_123`, `f_zero`, empty/singleton | falsifier + boundary controls |

## Green Lemma 16 interface (`GreenLemma16.lean`)

Label: **THEOREM (unconditional combinatorial core)** + **conditional
assembly**. Prior local core (`erdos241-green-b3`, unlanded) formalised
against this API and landed here; no `(7/2)^(1/3)`/White bound claimed.

| Theorem | Statement |
|---|---|
| `GreenB3.tripleCount_le` | `#{a+b-c=x} ≤ 2(1+|A|·1_A(x))`, B₃ `A⊆ℤ` |
| `GreenB3.green_lemma16` | `#{a+b-c-d=x} ≤ 2|A|(1+#{a-c=x})` — Green Lemma 16 |
| `GreenB3.isB3_of_isBr3` | API `IsBr 3 A` (ℕ) ⇒ Green `IsB3` (cast image) |
| `GreenB3.diffCount_cast` | API and Green `diffCount` agree after casting |
| `GreenB3.green_lemma16_nat` | Lemma 16 against API `IsBr`/`diffCount` |
| `GreenB3.energy_le_of_isBr3` | energy `#{a+b=c+d} ≤ 2|A|(1+|A|)` (Lemma 16 at `x=0`) |
| `GreenB3.sum_diffCount_sq` | `Σ_x r_{A-A}(x)² = #{a+b=c+d}` |
| `GreenB3.fc_white_of_assembly` | conditional: assembly input ⇒ FC White variant |

Checker: `python3 -O check_green_lemma16.py` (67 B₃ subsets of
`[1,8]` exhaustive, falsifiers `[1..5]`/`[1..10]` violate both bounds,
`{1,2,3}` interface falsifier, empty/singleton boundary).

## Green γ(p) > 1/7 (`GreenGamma.lean`)

Label: **PURE (Lean-certified analytic core piece)** + conditional
interface. Prior local core (`erdos241-green-gamma`, unlanded) landed
here against the Lemma 16 interface; independent certification of
Green's constant route (Acta Arith. 2001, §5), not a priority claim
and not a complete B₃ bound. Duplicate note: `nil-commits/Arithmetica4`
claims a stronger bound, not independently verified by us.

| Theorem | Statement |
|---|---|
| `Green241.integral_p` | `p(x)=5/2-40(x-1/2)^4`, `∫₀¹ p = 2` (fourth power; quadratic falsifier integral `-5/6`) |
| `Green241.norm_ptilde_even/odd` | `|p̃(πr)|` exact formulas, Green eq. (26) |
| `Green241.gamma_gt` | `γ(p) = 2(Σ_{r≥1}|p̃(πr)|^{4/3})^{-3} > 1/7` (60 exact-rational terms + paired tail, `S³ ≤ 13.9956 < 14`) |
| `Green241.const_M/B3/B4` | `(1+γ)/2 > 4/7`, `4/(1+γ) < 7/2`, `8/(1+γ) < 7` |
| `Green241.thm12_of_thm6` | conditional: Thm 6 ledger + `γ>1/7` ⇒ Thm 12 shape |
| `Green241.thm17_of_ledger` | conditional: supplied `m³ ≤ (4/(1+γ))N(1+δ)` ⇒ `m³ ≤ (7/2)N(1+δ)` |

Checker: `python3 -O check_gamma.py` (exact `Fraction` certificate,
mpmath cross-check `γ≈0.1429630`, quadratic-`p` and `R=12` truncation
falsifiers, positivity boundary controls).


## Green Theorem 12 pinning + Lemmas 7–10 (`GreenFourierCore.lean`)

Label: **THEOREM (classical Fourier core)** + **conditional
interface**. Theorem 12 pinned exactly on `ZMod (2N+v)`
(`lowEnergy`, `Thm12_statement` hypothesis, `≤X` representatives;
Green prints `<X` in Thm 12 vs `≤X` in Thm 6). Note Green silently
assumes `4 ∣ v`.

| Theorem | Statement |
|---|---|
| `lemma7_lipschitz` | Riemann-sum error `≤ K/M` (Green Lemma 7, Lipschitz form) |
| `geom_sum_norm_le`, `jordan_sin`, `lemma9_of_sin` | Lemma 9 core: `|Î| ≤ M/(2r)` shape |
| `lemma10_of_bounds` | Lemma 10 derivation, explicit `36C N³/(v²r²)` |
| `tail_inv_sq_le` | `Σ_{X<r≤Y} 1/r² ≤ 1/X` |
| `holder_four`, `thm6_energy_step` | (24) ⇒ `γN⁴(1-δ)⁴ ≤ 2Σa⁴` exact |
| `lowEnergy_zero`, `thm6_step_needs_24` | falsifier/boundary controls |

Checker: `python3 -O check_fourier_core.py`.

## Green Parseval + Lemma 8 (`GreenParsevalLemma8.lean`)

Label: **THEOREM (classical Fourier identities + Lemma 8)** +
remaining assembly wall. Definitions match `GreenFourierCore.fhat`.
Theorem 12 is not claimed.

| Theorem | Statement |
|---|---|
| `ortho_root_unity` | exact root-of-unity sum matching `fhat` |
| `parseval_fhat` | `Σ_r \|f̂(r)\|² = M Σ_x \|f(x)\|²` |
| `fhat_conv`, `parseval_fourth_moment` | `f̂(f⋆g)=f̂(f)f̂(g)` and `Σ \|f̂\|⁴ = M Σ \|(f⋆f)(z)\|²` |
| `circular_energy_eq_energyCount` | no wraparound for `A ⊆ {1,…,N}` in `ZMod (2N+v)`, `v>0` |
| `lemma8_discretization` | `\|Ĥ\| ≤ \|Ĝ\| ≤ (N+v)\|p̃(π\|r\|)\| + C\|r\|`, with `4∣v` and Lipschitz/bound hypotheses on `p` |
| `parseval_M2`, `parseval_zero`, `wraparound_fails_of_M_le_two_mul_N` | negative controls |

## Green smoothing assembly (19)–(24) (`GreenSmoothing.lean`)

Label: **THEOREM (classical assembly steps)** + **conditional
interface**. Theorem 12 is not claimed.

| Theorem | Statement |
|---|---|
| `greenH_eq_one_of_mem` | plateau `H z = 1` for `v/2 ≤ z.val ≤ N+v/2`; shifted `H(x+v/4)=1` for `v/4 ≤ x ≤ N+v/4` |
| `eq19` | polarised Parseval rearranged (19) |
| `norm_fhat_shift` | shifting `H` by `v/4` is a unit phase; Lemma 8 applies verbatim |
| `tail_assembly` | pointwise `K/r²` bounds sum to `≤ K/X` over `X<r≤Y` |
| `energy_of_assembly` | conditional (24) ⇒ `γN⁴(1-δ)⁴ ≤ 2Σ_{r≤X}|f̂(r)|⁴` |

Checker: `python3 -O check_smoothing.py` (exact plateau;
left-edge falsifier `H(11)≈0.428≠1` at `N=20,v=40`, so Green's
`v/N` error is real and the plateau range is load-bearing).

## Green Theorem 12 assembly (`GreenTheorem12Assembly.lean`)

Label: **THEOREM** for the smoothing assembly (19)–(24) and Green
Theorem 12, with explicit support `{1,…,N}`, mass `∑ f = N`, and
`4 ∣ v`. The §6 interval assembly that consumes this ledger is
proved in `GreenB3IntervalAssembly.lean`. Not a priority claim.

The landed `greenH` uses standard circular convolution, so the
plateau covering `{1,…,N}` is the shift by `v/2`. The paper's
`v/4` shift is recorded together with a left-edge falsifier at
`N=20`, `v=40`, `x=1`.

| Theorem | Statement |
|---|---|
| `H_eq_one_on_Icc`, `sum_f_mul_H_eq_N` | `H(x+v/2)=1` on `{1,…,N}`; `∑ f H_shift = N` under `SupportedMass` |
| `polarised_parseval_fhat`, `eq19_mass`, `eq19_triangle` | polarised Parseval and equation (19) |
| `lemma9_greenI`, `lemma8_green`, `lemma10_greenH` | Lemmas 8–10 on the landed smoother |
| `fhat_greenH_zero_le`, `tail_bound` | equation (21) and the high-frequency tail |
| `eq23_ptilde`, `eq24_of_smoothing` | equations (23)–(24) |
| `thm6_of_smoothing`, `thm12_fourth`, `thm12_unconditional` | Theorem 6/12 with explicit constants `512` and `2048` |
| `supportedMass_zero_fails`, `thm12_needs_mass` | `f=0` fails the mass hypothesis and the positive lower bound |
| `green_b3_upper_bound_of_assembly` | conditional: Theorem 12 + `GreenB3IntervalAssembly` ⇒ `GreenWhiteInput (4/7)` |

## Green §6 step L4 (`GreenSection6L4.lean`)

Label: **THEOREM (classical counting identity)**. With
`R(d) = tripleCount A d = #{a+b-c=d}`, `K(h) = diffCount A h`,
`quadCount A h = #{a+b-c-d=h}` (Green 2001 §6 notation):

| Theorem | Statement |
|---|---|
| `sum_tripleCount_sq_eq_sum_diffCount_mul_quadCount` / `section6_l4` | `Σ_d R(d)² = Σ_h K(h)·quadCount(h)` for every finite `A ⊆ ℤ`, no `B₃` needed (equal-triples bijection) |
| `sum_diffCount` | `Σ_h K(h) = \|A\|²` |
| `diffCount_zero_int` | `K(0) = \|A\|` |
| `sum_tripleCount_sq_le_of_isB3` | `B₃`: `Σ_d R(d)² ≤ 2\|A\| Σ_h K(h)(1+K(h))` (L4 + Lemma 16) |
| `sum_tripleCount_sq_le_closed_of_isB3` | `B₃`: `Σ_d R(d)² ≤ 2\|A\|(\|A\|² + 2\|A\|(1+\|A\|))` |
| `section6_l4_truncated_fails` | falsifier: truncating to `d ∈ A` fails at `{0,1}` (`18 ≠ 20`) |

Checker-first: `python3 -O check_green_section6_l4.py` (all 128
subsets of `{-2,…,4}`, bijection verified, 7 falsifiers rejected,
empty/singleton/`{0,1}=20` boundary, translation invariance).
This is the upper jaw only; it gives no lower bound for `Σ_d R(d)²`.

## Green §6 interval assembly (`GreenB3IntervalAssembly.lean`)

Label: **THEOREM** (classical formalisation of Green, *Acta Arith.*
100 (2001) §6). Not a priority claim. The named implication
`GreenB3IntervalAssembly` is proved as stated: a Theorem 12 ledger
on `SupportedMass` functions yields `GreenWhiteInput (4/7)`.
Parameters are `v = 4⌊N^{7/8}⌋`, `X = max 1 ⌊N^{2/7}⌋`,
`u = max 1 ⌊N^{7/10}⌋`, with the strict no-wrap condition `u < v`.

| Theorem | Statement |
|---|---|
| `greenB3IntervalAssembly` | exact `Green241Assembly.GreenB3IntervalAssembly` |
| `greenWhiteInput_four_sevenths` | `GreenWhiteInput (4/7)` via `green_b3_upper_bound_of_assembly` |
| `green_b3_counting_bound` | `f(N,3) ≤ ((7/2)^{1/3}+o(1)) N^{1/3}` |
| `mixedMoment_eq_M_mixedInt` | `Σ \|Â\|⁴\|Î\|² = (2N+v) #{a+b+i=c+d+j}` for `u < v` |
| `mixedInt_le_of_isBr3` | Lemma 16 mixed-count upper bound |
| `not_isBr3_Icc_one_five`, `lemma16_fails_without_b3` | `B₃` is load-bearing for Lemma 16 |
| `counting_bound_needs_b3` | `{1,…,8}` violates the `(7/2)N` cube bound |
| `wrap_collision_of_large_u` | `u = v+3` produces a modular collision |
| `interval_zero_fhat` | `u = 0` kills the interval transform |

## White γ-ledger attack (`WhiteGammaLedger.lean`)

Label: **THEOREM (classical Green 2001, unconditional)** + **EXACT WALL**.
The `1/7` in Theorem 12 is a weakening: `thm6_of_smoothing` proves the
ledger at Green's actual `γ(p) = 2/S³`, and landed `Green241.S_le`
certifies `γ(p) ≥ 1429/10000 = 0.1429 > 1/7` exactly (`143/1000` not
certified by `S_le`, falsifier).  Hence `GammaLedger (1429/10000)`
unconditionally (linearization case split is load-bearing: ledger
monotonicity in `γ` fails when `1 - 2048·thm12Error < 0`), and through
`gammaAssembly`, `GreenWhiteInput (11429/20000)` with `11429/20000 > 4/7`,
cube constant `40000/11429 < 7/2`.  White's constant is NOT claimed:
exact gap `0.149272132 - 1429/10000 = 0.006372132`; numerically
`γ(p) ≈ 0.1429633` (checker, computational), so Green's `p` cannot
supply `WhiteCertificate` (`∃ γ ≥ 0.149272132, GammaLedger γ`) — a
different smoothing certificate (White 2024) is the wall.
Checker: `python3 -O check_white_ledger.py`.

White's constant `c = 0.574636066` remains a separate ledger:
`WhiteGammaAssembly.gammaAssembly` parameterizes the §6 assembly by the
smoothing constant `γ` (Green-specific `1/7` enters only via the ledger;
error shape `2048·thm12Error` is Green's test-function shape), and
`white_of_gammaLedger` shows a ledger at `γ ≥ 0.149272132` — White's
smoothing certificate, assumed not proved — yields White's constant.
Checker: `python3 -O check_white_gamma.py`.
Draft #103 square-energy route: uniform bound open, wall
`γ < 16/25` counting lemma or `S > 1` falsifier. Clone inherits
plan, never status.

## Replay

```sh
python3 -O check_counting.py
lake exe cache get
lake build
lake env lean -DwarningAsError=true CountingAPI.lean
lake env lean -DwarningAsError=true GreenLemma16.lean
lake env lean -DwarningAsError=true GreenGamma.lean
lake env lean -DwarningAsError=true GreenFourierCore.lean
lake env lean -DwarningAsError=true GreenParsevalLemma8.lean
lake env lean -DwarningAsError=true GreenSmoothing.lean
lake env lean -DwarningAsError=true GreenTheorem12Assembly.lean
lake env lean -DwarningAsError=true GreenSection6L4.lean
lake env lean -DwarningAsError=true GreenB3IntervalAssembly.lean
lake env lean -DwarningAsError=true WhiteGammaAssembly.lean
lake env lean -DwarningAsError=true WhiteGammaLedger.lean
lake env lean -DwarningAsError=true WhiteGammaCap.lean
lake env lean -DwarningAsError=true WhiteMu2FirstStep.lean
lake env lean -DwarningAsError=true WhiteMu2Upper.lean
lake env lean -DwarningAsError=true WhiteMu2Sextic.lean
lake env lean -DwarningAsError=true WhiteMu2Octic.lean
python3 -O check_white_mu2.py
python3 -O check_white_mu2_upper.py
python3 -O check_white_mu2_sextic.py
python3 -O check_white_mu2_octic.py
python3 -O check_white_cap.py
python3 -O check_white_ledger.py
python3 -O check_white_gamma.py
python3 -O check_green_section6_l4.py
python3 -O check_smoothing.py
python3 -O check_fourier_core.py
python3 -O check_gamma.py
python3 -O check_green_lemma16.py
```

Green γ(p) bracket (`WhiteGammaCap.lean`): exact term bounds give
`14293/100000 ≤ γ(p) ≤ 1434/10000`, improving #424's ledger to
`GammaLedger (14293/100000)` / `GreenWhiteInput (114293/200000)` and
proving Green's `p` cannot reach White's `γ ≥ 0.149272132` (cap gap
`0.005872132`; `γ = 0.15` falsified for Green). White's certificate
(White 2024, via `inf ‖f*f‖₂²`) remains the wall. Checker:
`python3 -O check_white_cap.py`.

## White `inf ‖f*f‖₂²` first step (`WhiteMu2FirstStep.lean`)

Label: **THEOREM** (variational setup + floor + constant upper bound) +
**FALSIFIER** (naive mass/support route) + **EXACT WALL** (White's
lower bound).  White 2024 (Canad. Math. Bull. 67, published, not
ours): `μ₂² = inf ‖f*f‖₂² ∈ [0.574636066, 0.574642912]` over
`f : [-1/2,1/2] → ℝ≥0`, `∫f = 1`.  For the bounded-measurable
subclass (integrable, nonnegative, supported in `[-1/2,1/2]`,
bounded, mass 1; equality with White's infimum by approximation is
part of the wall, not proved):

| Theorem | Statement |
|---|---|
| `autoconv_nonneg/eq_zero_of_notMem/one_eq_zero` | `f*f ≥ 0`, supported in `[-1,1]`, `(f*f)(1)=0` |
| `integral_autoconv`, `setIntegral_autoconv` | mass of `f*f` is `1` |
| `half_le_energy` | `E(f) = ∫_{[-1,1]} (f*f)² ≥ 1/2` (Cauchy–Schwarz) |
| `admissible_constF`, `autoconv_constF`, `energy_constF` | constant `f₀` admissible, tent `1-\|t\|`, `E(f₀)=2/3` |
| `mu2sqBounded_mem` | bounded-class infimum in `[1/2, 2/3]` |
| `cs_floor_below_green_white` | `1/2 < 4/7 < 0.574636066 < 2/3`, gap `1/14`: mass+support alone reaches neither Green nor White |

Checker: `python3 -O check_white_mu2.py` (exact rationals; quadratic
`f(x)=7/12+5x²` has `E=14975/24948≈0.600249<2/3`, falsifying
constant-optimality — computational, Lean formalization is the next
flip; cap `a=-6` and boundary `a=12` controls).  No White/Green
constant claimed; wall is `E(f) ≥ 0.574636066` for all admissible
`f` (White's Fourier convex program) plus infimum identification.

## White `inf ‖f*f‖₂²` quartic upper bound (`WhiteMu2Upper.lean`)

Label: **THEOREM** (upper-bound improvement, unconditional) +
**EXACT WALL** (White's lower bound / infimum identification,
unchanged).  Quartic test function `f(x)=3/4-(9/2)x²+50x⁴` on
`[-1/2,1/2]` (numeric optimization over even polynomials: quadratic
optimum `≈0.59977`, quartic `≈0.58608`, rounded to clean rationals),
admissible in exactly `WhiteMu2FirstStep`'s bounded class (mass `1`,
`f=50(x²-9/200)²+519/800≥519/800>0`, `f(±1/2)=11/4`):

| Theorem | Statement |
|---|---|
| `admissible_quarticF` | quartic `f` admissible (same class as #430) |
| `autoconv_quarticF_nonneg/nonpos` | `f*f(t)=gPoly t` on `[0,1]`, `gPoly (-t)` on `[-1,0]`, degree-9 `gPoly` |
| `energy_quarticF` | `E(f)=3821180009/6518191680≈0.5862331451` exact |
| `mu2sqBounded_bracket_quartic` | `1/2 ≤ mu2sqBounded ≤ 3821180009/6518191680 < 3/5` |
| `quartic_energy_direction` | `1/2<4/7<0.574636066<E(f)<14975/24948<2/3`: no undershoot of White's lower bound |

Checker: `python3 -O check_white_mu2_upper.py` (exact rationals, two
independent routes; falsifiers `E≤0.586`, `E≤` White lower bound;
boundary `g(±1)=0`, autoconvolution mass `1`).  Bracket improves
`[1/2,2/3]` → `[1/2,3821180009/6518191680]`; remaining upper gap to
White's `0.574642912` is `≈0.01159` (sextic optimum `≈0.58110`
computational, not formalized).  No White/Green constant claimed.

## White `inf ‖f*f‖₂²` sextic upper bound (`WhiteMu2Sextic.lean`)

Label: **THEOREM** (upper-bound improvement, unconditional) +
**EXACT WALL** (White's lower bound / infimum identification,
unchanged).  Sextic test function
`f(x)=3947/6720+(19/2)x²-138x⁴+603x⁶` on `[-1/2,1/2]` (numeric
sextic optimum `E≈0.581101798`, rounded to clean rationals, mass
exactly `1`; positivity by the exact SOS
`603x²(x²-3/20)²+(429/10)(x²-1627/34320)²+94354297/192192000`),
admissible in exactly `WhiteMu2FirstStep`'s bounded class:

| Theorem | Statement |
|---|---|
| `admissible_sexticF` | sextic `f` admissible (same class as #430/#437) |
| `autoconv_sexticF_nonneg/nonpos` | `f*f(t)=gPoly t` on `[0,1]`, `gPoly (-t)` on `[-1,0]`, degree-13 `gPoly` |
| `energy_sexticF` | `E(f)=231417857351469731/398239733219328000≈0.5811018792` exact |
| `mu2sqBounded_bracket_sextic` | `1/2 ≤ mu2sqBounded ≤ 231417857351469731/398239733219328000 < 3821180009/6518191680` |
| `sextic_energy_direction` | `1/2<4/7<0.574636066<0.574642912<E(f)<3821180009/6518191680<3/5`: no undershoot |

Checker: `python3 -O check_white_mu2_sextic.py` (exact rationals,
two independent routes; falsifiers `E≤0.581`, `E≤` White upper
end, `c₆±10` perturbations worsen; boundary `g(1)=0`, mass `1`,
SOS).  Bracket improves `[1/2,3821180009/6518191680]` →
`[1/2,231417857351469731/398239733219328000]`; remaining upper gap
to White's `0.574642912` is `≈0.00646`.  No White/Green constant
claimed; lower-bound certificate remains the wall.

## White `inf ‖f*f‖₂²` octic upper bound (`WhiteMu2Octic.lean`)

Label: **THEOREM** (upper-bound improvement only, unconditional) +
**EXACT WALL** (White's lower bound / infimum identification,
unchanged).  Octic test function
`f(x)=56797/80640-(19/2)x²+316x⁴-2776x⁶+7681x⁸` on `[-1/2,1/2]`
(numeric octic optimum `E≈0.578769293`, rounded to clean rationals,
mass exactly `1`; positivity by the exact SOS
`7681x⁴(x²-1388/7681)²+(500652/7681)(x²-145939/2002608)²+133892713/373820160`),
admissible in exactly `WhiteMu2FirstStep`'s bounded class:

| Theorem | Statement |
|---|---|
| `admissible_octicF` | octic `f` admissible (same class as #430/#437/#445) |
| `autoconv_octicF_nonneg/nonpos` | `f*f(t)=gPoly t` on `[0,1]`, `gPoly (-t)` on `[-1,0]`, degree-17 `gPoly` |
| `energy_octicF` | `E(f)=106861964042014278654886933/184636539772268663439360000≈0.578769317134` exact |
| `mu2sqBounded_bracket_octic` | `1/2 ≤ mu2sqBounded ≤ 106861964042014278654886933/184636539772268663439360000 < 231417857351469731/398239733219328000` (sextic #445) |
| `octic_energy_direction` | `1/2<4/7<0.574636066<0.574642912<E(f)<231417857351469731/398239733219328000<3821180009/6518191680<3/5`: no undershoot |

Checker: `python3 -O check_white_mu2_octic.py` (exact rationals,
two independent routes + Gauss–Legendre numeric; falsifiers
`E≤0.5787`, `E≤` White upper end, `c₈±10` perturbations worsen;
boundary `g(1)=0`, `f(1/2)≈4.708<5`, mass `1`, SOS).  Bracket
improves `[1/2,231417857351469731/398239733219328000]` →
`[1/2,106861964042014278654886933/184636539772268663439360000]`;
remaining upper gap to White's `0.574642912` is `≈0.00413`
(was `≈0.00646` sextic).  Classical credit Green 2001 / White 2024;
no White/Green constant claimed, no priority claim; White lower
bound `0.574636066` / `γ ≥ 0.149272132` certificate remains the wall.

## Transfer certificate: energy lower bound → `B₃` cube constant (`WhiteTransferStep.lean`, `WhiteTransfer.lean`)

Label: **THEOREM** (unconditional transfer, Fourier-free, no γ-ledger)
+ **EXACT WALL** for this route (limit `2/ν₂²`, see below).

Exact statement (`greenWhiteInput_of_energy_lower`): for every `c > 0`,
if `c ≤ energy f` for every bounded admissible `f`
(`White241Mu2.Admissible`, the class of `WhiteMu2FirstStep`), then
`GreenWhiteInput c`, i.e. `f(N,3) ≤ ((2/c)^{1/3} + o(1)) N^{1/3}`.

Classical ingredients, credited by name (not ours): the discretization
in White's Corollary 3 and the cube-root step of his Corollary 2
(E. P. White, Canad. Math. Bull. 67 (2024) 108–121); Green's Lemma 16
(Acta Arith. 100 (2001), landed here as `GreenB3.green_lemma16_nat`);
the Sidon window bound (`k` Sidon points in a window of length `ℓ`
give `k(k−1) ≤ 2ℓ`).

| Theorem | Statement |
|---|---|
| `stepF_admissible` | step profile `(L/|P|)Σ_p 1_{[0,1/L)}(x+1/2−σp/L)` is admissible when `σp+1 ≤ L` |
| `energy_stepF_le` | `energy(stepF) ≤ L·Q/|P|⁴`, `Q` = additive quadruples of the positions |
| `Qnat_eq_sum` | quadruples of the cells `A×[0,u)` = `Σ_{t∈[0,u)⁴} quadCount(A, j+j'−i−i')` |
| `Qnat_le` | for `B₃` `A`: `Q ≤ 2m(u⁴ + u³D)`, `D = #{(a,c): |a−c| ≤ 2u}` |
| `window_card`, `nearPairs_sq` | `k² − k ≤ 8u` per window; `D² ≤ 16 m² u` |
| `transfer_bound` | finite form: `c m³ u ≤ 2(N+u+1)(u+D)` |
| `eventually_cube` | `u = ⌊δN/8⌋+1`: eventually `c m³ ≤ 2(1+δ)N` for all `B₃` `A ⊆ [1,N]` |
| `greenWhiteInput_of_energy_lower` | the transfer certificate (above) |
| `greenWhiteInput_half` | consumer 1, unconditional: `GreenWhiteInput (1/2)` (cube constant `4`, independent of Green's Fourier route) |
| `fc_white_of_energy_lower` | consumer 2: White's lower bound `0.574636066` on the bounded class ⇒ FC White variant directly, no γ-ledger |
| `greenWhiteInput_of_ultra_lower`, `ultra_constant_lt_white`, `ultra_constant_cube_lt` | consumer 3: the 128-digit enclosure `ν₂² = 0.5746396071515…` (A. Rechnitzer, arXiv:2602.07292, Feb 2026), rounded down to `0.574639607151`, ⇒ cube root `(2/0.574639607151)^{1/3} < (2/0.574636066)^{1/3}`; cube `< 1.51547³` |
| `transfer_ceiling`, `transfer_ceiling_cube` | certified ceiling: any usable `c` is `≤` the decic witness energy, so this route never certifies a cube constant `≤ 3.4631` |
| `b3_load_bearing`, `b3_load_bearing_not_b3` | falsifier: for `A = {1,2,3}` (not `B₃`) the cube conclusion fails at `N = 3` |

Consumers 2 and 3 take the published lower bound as a hypothesis; the
lower bound itself is not proved in Lean (that is the wall).

Route limit (EXACT WALL, numerical + KKT, not in Lean): within the
class of large-scale Fourier/variance profiles of smoothed `B₃` sets,
the best constant is exactly `2/ν₂²`.  The minimizer's
`F*F*F̃` is flat at `ν₂²` on its support and smaller outside
(numerics), so it is `B₃`-feasible: the extremal certificate is
accepted, not rejected, and no improvement exists inside the class.
Beating `(2/ν₂²)^{1/3} ≈ 1.5154612` needs small-scale `B₃` structure
that the profile does not see.

Checker: `python3 check_white_transfer.py` (and `-O`): exact-rational
step energies vs `L·Q/|P|⁴` and the `1/2` floor; `Q ≤ 2m(u⁴+u³D)` and
`D² ≤ 16m²u` on all 236 `B₃` subsets of `[1,12]`, `u ≤ 4`; falsifier
(`[1..12]`, `u = 2` violates the `Q` bound); constants.

## First-moment deficit (`DeficitMoment.lean`)

Label: **THEOREM** (finite, unconditional) + **EXACT WALL** for beating White
with it (see below).

Notation: `Q(x) = #{a+b-c-d = x}` (`GreenB3.quadCount`),
`T(y) = #{u+v-w = y}` (`GreenB3.tripleCount`), `k = |A|`.

| Declaration | Statement |
|---|---|
| `White241Deficit.quadCount_eq_sum_tripleCount_first` | `Q(x) = Σ_{a∈A} T(a-x)` (any finite `A`) |
| `White241Deficit.first_moment` | `Q(x)·x = 2(Σ_a a·T(a-x) − Σ_a a·T(x+a))` (any finite `A`) |
| `White241Deficit.deficit_le` | B₃, `x ∉ A−A`, `A ⊆ [lo,hi]` ⇒ `Q(x)(2(hi−lo)+x) ≤ 4k(hi−lo)` |
| `White241Deficit.deficit_le_abs` | same with `|x|` |
| `White241Deficit.quadCount_lt_two_card` | nonempty B₃, `x ∉ A−A` ⇒ `Q(x) < 2k` (strict Lemma 16) |
| `White241Deficit.diameter_ge_of_deficit` | `Q(x)|x| ≤ 2(hi−lo)(2k−Q(x))` |
| `White241Deficit.deficit_sharp_family` | `{0,1,D−3,D}`, `D ≥ 13`: B₃, `x = 2D−4 ∉ A−A`, `16(D−1) ≤ Q(x)(2D+x)` vs `4kD = 16D` |
| `White241Deficit.deficit_constant_optimal` | for every `c < 4` the inequality with `c` in place of `4` fails for some B₃ set |
| `White241Deficit.b3_load_bearing`, `b3_load_bearing_not_b3` | fails for non-B₃ `{0,1,2}` at `x = 3 ∉ A−A` |
| `White241Deficit.offDiff_load_bearing`, `isB3_014` | fails for B₃ `{0,1,4}` at `x = 4 ∈ A−A` |

All warning-fatal, standard axioms only (`propext`, `Classical.choice`,
`Quot.sound`), no `sorry`.

**Mechanism.** The first-moment identity holds for every finite set. Off
`A − A`, Green's threefold bound `GreenB3.tripleCount_le` makes both weights
`a ↦ T(a−x)` and `a ↦ T(x+a)` take values in `{0,1,2}`; both have mass `Q(x)`.
Two such weights on `[lo,hi]` differ in first moment by at most
`(hi−lo)(2k−Q(x))`, which is the deficit inequality. So the inequality is the
first moment of Green's threefold multiplicity bound, and the constant `4` is
optimal (`deficit_constant_optimal`).

**Wall for beating White.** In the profile limit (`k³/N → κ`, density `f` on
`[0,1]`) the threefold bound reads `κ·(f*f*f̃) ≤ 2` pointwise, and the deficit
inequality reads `κ g(t) ≤ 4/(2+|t|)` for the fourfold density `g`; the second
follows from the first by the same first-moment argument. The first variation
of `‖f*f‖₂²` is `4·f*f*f̃`, so at the minimizer of White's problem
`f*f*f̃ ≡ ν₂²` on the support (Lagrange condition). Hence the optimal profile
already satisfies the threefold bound with equality on `[0,1]` at
`κ = 2/ν₂²`, and with it the deficit envelope and its quantile form. Numerically
(`diagnose_deficit_profile.py`, step profiles `n = 100…800`) `f*f*f̃` is flat to
machine precision on the interior, stays below `ν₂²` outside `[0,1]`, and the
envelope ratio `sup g(t)(2+|t|)/(2g(0))` is `1 + O(1/n)` with the excess inside
the first step. So every bound that uses only `T(s) ≤ 2` off `A` caps at
`2/ν₂²`, the White–Rechnitzer value. The tangency recorded in #501 is this
identity, not a numerical coincidence.

**What remains.** At `κ = 2/ν₂²` the bound is tight only if `T(s) = 2` for
almost every `s ∈ [0,N]`: `A + A − A` would cover almost all of `[0,N]`, each
point exactly once as `c + d − b` with `c ≠ d`. A strict improvement on White
needs an argument that rules out this near-perfect unique covering at the
optimal profile; the pointwise bound `T(s) ≤ 2` and its moments cannot do it.

Credit: B. Green, Acta Arith. 100 (2001), §6 (Lemma 16 and the threefold
bound); E. P. White, Canad. Math. Bull. 67 (2024); A. Rechnitzer,
arXiv:2602.07292. The deficit inequality was first written (not formalized)
in the description of #501.

Checker: `check_deficit_moment.py` (exact integers, normal and `-O`): 788 B₃
sets with `max ≤ 22`, 79,350 off-difference shifts (identity, weights `≤ 2`,
deficit, strict Lemma 16, diameter form), identity on 400 random non-B₃ sets,
both falsifiers, sharpness family `D = 13…80`. Largest observed ratio
`336/352`, at `{0,1,19,22}`, `x = −40`.
