/-
Erdős #241 — Green Theorem 12 pinning + Lemmas 7–10 Fourier core.

Label: THEOREM (classical Fourier core pieces, Green Acta Arith. C.4
(2001) §5) + conditional interface.  NOT a complete B₃ upper bound,
NOT a priority claim.  `γ(p) > 1/7` (`GreenGamma.lean`) and Lemma 16
(`GreenLemma16.lean`) are landed; this file pins Theorem 12 exactly
and proves the elementary Fourier lemmas its proof consumes:

* Lemma 7 (Riemann-sum error), Lipschitz form — proved;
* Lemma 9 core (geometric-sum bound `2/‖ζ-1‖` for `‖ζ‖=1` + Jordan
  sine bound) — proved;
* Lemma 10 derivation from (20) + Lemma 8/9 bounds — proved
  (the bounds themselves are the stated hypotheses);
* tail bound `Σ_{X<r≤Y} 1/r² ≤ 1/X` (Lemma 10 application) — proved;
* Hölder step (24) ⇒ Theorem 6 energy lower bound — proved from
  Mathlib Hölder, exact `(1-δ)⁴` form (Green absorbs the fourth
  power into the constant `C`);
* Theorem 12 statement pinned on `ZMod (2N+v)` with `E(X)` defined
  over integer representatives `0<|r|≤X` (needs `2X < 2N+v` for the
  representatives to be distinct mod `2N+v`; Green states Thm 6 with
  `≤X` and prints Thm 12 with `<X`, an inconsistency we pin to `≤`).

Exact wall: Lemma 8 (`|Ĥ| ≤ |Ĝ| ≤ (N+v)|p̃(πr)| + C|r|`, via Lemma 7
applied to `p(x)e^{πirx}` and the discretisation (16)–(18)), Parseval
identity (19) on `ZMod (2N+v)`, and the smoothing assembly
(19)–(24) remain unproved; Theorem 12 itself is a stated hypothesis
(`Thm12_statement`), never smuggled in.  Note Green silently assumes
`4 ∣ v` (uses `v/4`, `N+v/2`); any formalisation of (16)–(18) must
pin that.
-/
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.IntervalIntegral
import Mathlib.Data.ZMod.Basic

open Finset Real intervalIntegral

namespace Green241Fourier

noncomputable section

/-! ## Theorem 12 pinned exactly (Green §5, p. 376)

`f : {1,…,N} → ℝ`, `Σ f = N`, regarded on `Z_{2N+v}`;
`f̂(r) = Σ_x f(x) ω^{rx}`, `ω = e^{2πi/(2N+v)}`;
`E(X) = Σ_{0<|r|≤X} |f̂(r)|⁴`; conclusion
`E(X) ≥ (1/7) N⁴ (1 - C (v/N + N²/(v²X) + X²/N))`. -/

/-- Green's Fourier transform on `ZMod M`, `f̂(r) = Σ_x f(x) ω^{rx}`
with `ω = exp(2πi/M)` (Green §2 convention, no conjugation). -/
def fhat {M : ℕ} (f : ZMod M → ℂ) (r : ZMod M) : ℂ :=
  ∑ x : ZMod M, f x *
    Complex.exp (2 * Real.pi * Complex.I / M) ^ (r.val * x.val)

/-- Low-frequency energy `E(X) = Σ_{0<|r|≤X} |f̂(r)|⁴` over integer
representatives.  Distinct mod `2N+v` iff `2X < 2N+v`. -/
def lowEnergy (N v X : ℕ) (f : ZMod (2 * N + v) → ℂ) : ℝ :=
  ∑ r ∈ (Finset.Icc (-(X : ℤ)) X) \ {0},
    ‖fhat f ((r : ℤ) : ZMod (2 * N + v))‖ ^ 4

/-- **Theorem 12 statement — hypothesis, NOT proved.**  `f` is the
extension by zero of a function on `{1,…,N}` with `Σ f = N`
(suppressed into `f` here, as in `Green241.Thm6_statement`). -/
def Thm12_statement : Prop :=
  ∃ C : ℝ, ∀ N v X : ℕ, ∀ f : ZMod (2 * N + v) → ℂ,
    0 < N → 0 < v → 0 < X → 2 * X < 2 * N + v →
    (1 / 7) * N ^ 4 * (1 - C * (v / N + N ^ 2 / (v ^ 2 * X) + X ^ 2 / N))
      ≤ lowEnergy N v X f

/-- Boundary control: zero function has zero low-frequency energy, so
the `Σ f = N` hypothesis in Theorem 12 is load-bearing. -/
theorem lowEnergy_zero (N v X : ℕ) : lowEnergy N v X 0 = 0 := by
  simp [lowEnergy, fhat]

/-! ## Lemma 7 (Green p. 373): Riemann-sum error

Green: `r : [0,1] → ℝ` piecewise C¹, `M` integer,
`|∫₀¹ r - (1/M) Σ_{0≤n<M} r(n/M)| ≤ ‖r'‖∞ / M`.
We prove the continuous Lipschitz form with constant `K/M`, which
implies Green's form for C¹ `r` with `K = ‖r'‖∞`.  Falsifier/sharpness:
`r(x)=x` gives error exactly `1/(2M)` (checker), so `K/M` is within
a factor 2 of sharp; constant `r` gives error `0`. -/

/-- Lemma 7, Lipschitz form. -/
theorem lemma7_lipschitz {r : ℝ → ℝ} {K : ℝ} (hK : 0 ≤ K)
    (hr : Continuous r)
    (hlip : ∀ x ∈ Set.Icc (0 : ℝ) 1, ∀ y ∈ Set.Icc (0 : ℝ) 1,
      |r x - r y| ≤ K * |x - y|)
    {M : ℕ} (hM : 0 < M) :
    |(∫ x in (0 : ℝ)..1, r x) - (1 / M) * ∑ n ∈ Finset.range M, r (n / M)|
      ≤ K / M := by
  have hM' : (0 : ℝ) < M := by exact_mod_cast hM
  -- Split the integral into panels `[n/M, (n+1)/M]`.
  have hsplit : (∫ x in (0 : ℝ)..1, r x)
      = ∑ n ∈ Finset.range M, ∫ x in (n / M : ℝ)..((n + 1) / M), r x := by
    rw [← intervalIntegral.sum_integral_adjacent_intervals]
    · congr 1
      · simp
      · field_simp
    · intro i _
      exact hr.intervalIntegrable _ _
  have hpanel : ∀ n ∈ Finset.range M,
      |(∫ x in (n / M : ℝ)..((n + 1) / M), r x) - (1 / M) * r (n / M)|
        ≤ K / M ^ 2 := by
    intro n hn
    have hnM : n < M := Finset.mem_range.mp hn
    have ha : (n : ℝ) / M ∈ Set.Icc (0 : ℝ) 1 := by
      constructor
      · positivity
      · rw [div_le_one hM']; exact_mod_cast hnM.le
    have hconst : (∫ x in (n / M : ℝ)..((n + 1) / M), r (n / M))
        = (1 / M) * r (n / M) := by
      rw [intervalIntegral.integral_const]
      simp [smul_eq_mul]
      field_simp
      ring
    rw [← hconst, ← intervalIntegral.integral_sub (hr.intervalIntegrable _ _)
      (intervalIntegrable_const)]
    calc |∫ x in (n / M : ℝ)..((n + 1) / M), (r x - r (n / M))|
        ≤ (K / M) * |((n + 1) / M : ℝ) - n / M| := by
          apply intervalIntegral.norm_integral_le_of_norm_le_const
          intro x hx
          rw [Set.uIoc_of_le (by
            apply div_le_div_of_nonneg_right _ hM'.le
            · simp
            · positivity)] at hx
          have hx1 : x ∈ Set.Icc (0 : ℝ) 1 := by
            constructor
            · linarith [hx.1, ha.1]
            · have : x ≤ ((n : ℝ) + 1) / M := by
                have h := hx.2
                push_cast at h ⊢; linarith
              refine le_trans this ?_
              rw [div_le_one hM']
              have : (n : ℝ) + 1 ≤ M := by exact_mod_cast hnM
              linarith
          rw [Real.norm_eq_abs]
          refine le_trans (hlip x hx1 _ ha) ?_
          have : |x - n / M| ≤ 1 / M := by
            rw [abs_le]
            constructor
            · have : (0 : ℝ) ≤ x - n / M := by linarith [hx.1]
              linarith [one_div_pos.mpr hM']
            · have h2 : x ≤ ((n : ℝ) + 1) / M := by
                have h := hx.2
                push_cast at h ⊢; linarith
              have : x - n / M ≤ 1 / M := by
                rw [div_add' _ _ _ (ne_of_gt hM')] at h2
                linarith
              linarith
          calc K * |x - n / M| ≤ K * (1 / M) :=
                mul_le_mul_of_nonneg_left this hK
            _ = K / M := by ring
      _ = K / M ^ 2 := by
          have : |((n + 1) / M : ℝ) - n / M| = 1 / M := by
            rw [abs_of_nonneg (by
              apply sub_nonneg.mpr
              apply div_le_div_of_nonneg_right _ hM'.le
              · simp
              · positivity)]
            field_simp
            ring
          rw [this]; ring
  have hdiff : (∫ x in (0 : ℝ)..1, r x)
        - (1 / M) * ∑ n ∈ Finset.range M, r (n / M)
      = ∑ n ∈ Finset.range M,
          ((∫ x in (n / M : ℝ)..((n + 1) / M), r x) - (1 / M) * r (n / M)) := by
    rw [hsplit, Finset.mul_sum, Finset.sum_sub_distrib]
  rw [hdiff]
  calc |∑ n ∈ Finset.range M,
        ((∫ x in (n / M : ℝ)..((n + 1) / M), r x) - (1 / M) * r (n / M))|
      ≤ ∑ n ∈ Finset.range M, K / M ^ 2 :=
        le_trans (Finset.abs_sum_le_sum_abs _ _)
          (Finset.sum_le_sum hpanel)
    _ = K / M := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        field_simp

/-- Boundary control: constant functions have zero Lemma 7 error. -/
theorem lemma7_const (c : ℝ) {M : ℕ} (hM : 0 < M) :
    |(∫ _x in (0 : ℝ)..1, c) - (1 / M) * ∑ _n ∈ Finset.range M, c| = 0 := by
  simp [intervalIntegral.integral_const, Finset.sum_const, Finset.card_range]
  field_simp

/-! ## Lemma 9 core (Green p. 374): interval Fourier bound

Green: `I = 1_{1,…,v/4}` on `Z_{2N+v}`, `0<|r|≤N+v/2` implies
`|Î(r)| ≤ 3N/|r|`, via geometric progression and a sine estimate.
We prove the two ingredients: the geometric-sum bound for `‖ζ‖=1`
and Jordan's inequality `2θ/π ≤ sin θ` on `[0,π/2]`, which together
give `|Î(r)| ≤ (2N+v)/(2|r|)` — stronger than Green when `v ≤ N`.
Falsifier: `r=0` gives `Î(0)=v/4`, so `r≠0` is load-bearing. -/

/-- Geometric-sum core of Lemma 9: `‖ζ‖=1`, `ζ≠1` implies
`‖Σ_{x<u} ζˣ‖ ≤ 2/‖ζ-1‖`. -/
theorem geom_sum_norm_le {ζ : ℂ} (hζ1 : ‖ζ‖ = 1) (hζ : ζ ≠ 1) (u : ℕ) :
    ‖∑ x ∈ Finset.range u, ζ ^ x‖ ≤ 2 / ‖ζ - 1‖ := by
  have h : (ζ - 1) * ∑ x ∈ Finset.range u, ζ ^ x = ζ ^ u - 1 := by
    rw [geom_sum_mul]; ring
  have hpos : 0 < ‖ζ - 1‖ := by
    rw [norm_pos_iff, sub_ne_zero]; exact hζ
  rw [le_div_iff₀ hpos]
  calc ‖∑ x ∈ Finset.range u, ζ ^ x‖ * ‖ζ - 1‖
      = ‖ζ ^ u - 1‖ := by rw [← norm_mul, mul_comm, h]
    _ ≤ ‖ζ ^ u‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
    _ = 2 := by simp [norm_pow, hζ1]

/-- Jordan's inequality: `2θ/π ≤ sin θ` for `θ ∈ [0, π/2]`. -/
theorem jordan_sin {θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ ≤ Real.pi / 2) :
    2 * θ / Real.pi ≤ Real.sin θ := by
  have hconc := Real.strictConcaveOn_sin_Icc.concaveOn
  have ht : (0 : ℝ) ≤ 2 * θ / Real.pi := by positivity
  have ht1 : 2 * θ / Real.pi ≤ 1 := by
    rw [div_le_one Real.pi_pos]
    linarith [Real.pi_pos]
  have key := hconc (Set.left_mem_Icc.mpr Real.pi_pos.le)
    (show Real.pi / 2 ∈ Set.Icc (0 : ℝ) Real.pi from
      ⟨by positivity, by linarith [Real.pi_pos]⟩)
    (sub_nonneg.mpr ht1) ht (by ring)
  simp only [smul_eq_mul, Real.sin_zero, Real.sin_pi_div_two] at key
  have hθ : (1 - 2 * θ / Real.pi) * 0 + (2 * θ / Real.pi) * (Real.pi / 2) = θ := by
    field_simp
  rw [hθ] at key
  linarith

/-- Lemma 9 shape: interval transform bound from the two cores.
If `Î = Σ_{x<u} ζˣ` with `ζ = exp(2πir/M)`, `0<r≤M/2`, then
`|Î| ≤ M/(2r)`.  Here abstracted over `ζ` with
`‖ζ-1‖ = 2 sin(πr/M)` supplied (exact trig identity). -/
theorem lemma9_of_sin {ζ : ℂ} (hζ1 : ‖ζ‖ = 1) (hζ : ζ ≠ 1) (u : ℕ)
    {M r : ℝ} (hM : 0 < M) (hr : 0 < r) (hrM : r ≤ M / 2)
    (hsin : ‖ζ - 1‖ = 2 * Real.sin (Real.pi * r / M)) :
    ‖∑ x ∈ Finset.range u, ζ ^ x‖ ≤ M / (2 * r) := by
  refine le_trans (geom_sum_norm_le hζ1 hζ u) ?_
  rw [hsin]
  have hθ : Real.pi * r / M ≤ Real.pi / 2 := by
    rw [div_le_iff₀ hM]
    nlinarith [Real.pi_pos]
  have hj := jordan_sin (by positivity) hθ
  have hsinpos : 0 < Real.sin (Real.pi * r / M) := by
    apply Real.sin_pos_of_pos_of_lt_pi (by positivity)
    linarith [Real.pi_pos, hθ]
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have h2 : 2 * (Real.pi * r / M) / Real.pi = 2 * r / M := by
    field_simp
  rw [h2] at hj
  nlinarith [hj, hM, hr, hsinpos]

/-! ## Lemma 10 derivation (Green p. 374)

Green: `|Ĥ(r)| ≤ C N³/(v²|r|²)` from (20)
`|Ĥ(r)| = (4/v²)|Ĝ(r)|·|Î(r)|²`, `|Ĝ(r)| ≤ CN` (Lemma 8 corollary)
and `|Î(r)| ≤ 3N/|r|` (Lemma 9).  Pure algebra once those are
supplied; we prove it with explicit constant `36C`. -/

theorem lemma10_of_bounds {H G I C N v r : ℝ}
    (hC : 0 ≤ C) (hN : 0 ≤ N) (hv : 0 < v) (hr : 0 < r)
    (hG0 : 0 ≤ G) (hI0 : 0 ≤ I)
    (h20 : H = (4 / v ^ 2) * G * I ^ 2)
    (hG : G ≤ C * N) (hI : I ≤ 3 * N / r) :
    H ≤ 36 * C * N ^ 3 / (v ^ 2 * r ^ 2) := by
  rw [h20, div_le_iff₀ (by positivity)]
  have hI2 : I ^ 2 ≤ (3 * N / r) ^ 2 :=
    pow_le_pow_left₀ hI0 hI 2
  have step : (4 / v ^ 2) * G * I ^ 2 * (v ^ 2 * r ^ 2)
      ≤ (4 / v ^ 2) * (C * N) * (3 * N / r) ^ 2 * (v ^ 2 * r ^ 2) := by
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact mul_le_mul hG hI2 (by positivity) (by positivity)
  refine le_trans step (le_of_eq ?_)
  field_simp
  ring

/-- Tail bound for the Lemma 10 application (Green p. 375):
`Σ_{X<r≤Y} 1/r² ≤ 1/X - 1/Y ≤ 1/X` for `0<X≤Y`, by telescoping
`1/r² ≤ 1/(r-1) - 1/r`.  Falsifier: `X=0` diverges. -/
theorem tail_inv_sq_le_sub {X Y : ℕ} (hX : 0 < X) (hXY : X ≤ Y) :
    ∑ r ∈ Finset.Ioc X Y, (1 : ℝ) / r ^ 2 ≤ 1 / X - 1 / Y := by
  induction Y, hXY using Nat.le_induction with
  | base => simp
  | succ Y hXY ih =>
    rw [Finset.sum_Ioc_succ_top (by omega : X < Y + 1)]
    have hY : (0 : ℝ) < Y := by exact_mod_cast lt_of_lt_of_le hX hXY
    have hstep : (1 : ℝ) / (Y + 1) ^ 2 ≤ 1 / Y - 1 / (Y + 1) := by
      have e : (1 : ℝ) / Y - 1 / (Y + 1) = 1 / (Y * (Y + 1)) := by
        field_simp
        ring
      rw [e, div_le_div_iff₀ (by positivity) (by positivity)]
      push_cast
      nlinarith [hY]
    have hcast : ((Y + 1 : ℕ) : ℝ) = (Y : ℝ) + 1 := by push_cast; ring
    rw [hcast] at *
    linarith [ih, hstep]

theorem tail_inv_sq_le {X Y : ℕ} (hX : 0 < X) (hXY : X ≤ Y) :
    ∑ r ∈ Finset.Ioc X Y, (1 : ℝ) / r ^ 2 ≤ 1 / X := by
  refine le_trans (tail_inv_sq_le_sub hX hXY) ?_
  have : (0 : ℝ) ≤ 1 / Y := by positivity
  linarith

/-! ## Hölder step: (24) ⇒ Theorem 6 (Green p. 375)

Green: `Σ_{1≤r≤X} |f̂(r)|·|p̃(πr)| ≥ N(1-Cδ)` (24), then Hölder
`(4,4/3)` gives `E(X) ≥ γ(p) N⁴ (1-Cδ)` with
`γ(p) = 2(Σ_{r≥1}|p̃(πr)|^{4/3})^{-3}` and `E` counting both signs.
Exact form proved: `γ N⁴ (1-δ)⁴ ≤ 2 Σ_{r≤X} a_r⁴`. -/

/-- Finite Hölder `(4,4/3)`: `(Σ a_r b_r)⁴ ≤ (Σ a_r⁴)(Σ b_r^{4/3})³`
for nonnegative `a, b`. -/
theorem holder_four {ι : Type*} (s : Finset ι) {a b : ι → ℝ}
    (ha : ∀ i ∈ s, 0 ≤ a i) (hb : ∀ i ∈ s, 0 ≤ b i) :
    (∑ i ∈ s, a i * b i) ^ 4
      ≤ (∑ i ∈ s, a i ^ 4) * (∑ i ∈ s, b i ^ ((4 : ℝ) / 3)) ^ 3 := by
  have hpq : Real.IsConjExponent 4 (4 / 3) := by
    constructor <;> norm_num
  have h := Real.inner_le_Lp_mul_Lq s a b hpq ha hb
  have hA : 0 ≤ ∑ i ∈ s, a i ^ (4 : ℝ) :=
    Finset.sum_nonneg fun i hi => Real.rpow_nonneg (ha i hi) _
  have hB : 0 ≤ ∑ i ∈ s, b i ^ ((4 : ℝ) / 3) :=
    Finset.sum_nonneg fun i hi => Real.rpow_nonneg (hb i hi) _
  have hsum : 0 ≤ ∑ i ∈ s, a i * b i :=
    Finset.sum_nonneg fun i hi => mul_nonneg (ha i hi) (hb i hi)
  have h4 := pow_le_pow_left₀ hsum h 4
  have e1 : ((∑ i ∈ s, a i ^ (4 : ℝ)) ^ ((1 : ℝ) / 4)) ^ 4
      = ∑ i ∈ s, a i ^ 4 := by
    rw [← Real.rpow_natCast _ 4, ← Real.rpow_mul hA]
    norm_num
    exact Finset.sum_congr rfl fun i _ => by
      rw [← Real.rpow_natCast (a i) 4]
  have e2 : ((∑ i ∈ s, b i ^ ((4 : ℝ) / 3)) ^ ((1 : ℝ) / (4 / 3))) ^ 4
      = (∑ i ∈ s, b i ^ ((4 : ℝ) / 3)) ^ 3 := by
    rw [← Real.rpow_natCast _ 4, ← Real.rpow_mul hB]
    norm_num
    rw [← Real.rpow_natCast _ 3]
  calc (∑ i ∈ s, a i * b i) ^ 4
      ≤ ((∑ i ∈ s, a i ^ (4 : ℝ)) ^ ((1 : ℝ) / 4)
          * (∑ i ∈ s, b i ^ ((4 : ℝ) / 3)) ^ ((1 : ℝ) / (4 / 3))) ^ 4 := h4
    _ = (∑ i ∈ s, a i ^ 4) * (∑ i ∈ s, b i ^ ((4 : ℝ) / 3)) ^ 3 := by
        rw [mul_pow, e1, e2]

/-- Theorem 6 energy step, exact form: (24) + Hölder + `γ = 2/S³`
gives `γ N⁴ (1-δ)⁴ ≤ 2 Σ a_r⁴` (the `2` is the two signs in `E`). -/
theorem thm6_energy_step {ι : Type*} (s : Finset ι) {a b : ι → ℝ}
    (ha : ∀ i ∈ s, 0 ≤ a i) (hb : ∀ i ∈ s, 0 ≤ b i)
    {N δ S : ℝ} (hN : 0 ≤ N) (hδ : 0 ≤ 1 - δ) (hS : 0 < S)
    (h24 : N * (1 - δ) ≤ ∑ i ∈ s, a i * b i)
    (hSle : ∑ i ∈ s, b i ^ ((4 : ℝ) / 3) ≤ S) :
    (2 / S ^ 3) * N ^ 4 * (1 - δ) ^ 4 ≤ 2 * ∑ i ∈ s, a i ^ 4 := by
  have hB : 0 ≤ ∑ i ∈ s, b i ^ ((4 : ℝ) / 3) :=
    Finset.sum_nonneg fun i hi => Real.rpow_nonneg (hb i hi) _
  have hA : 0 ≤ ∑ i ∈ s, a i ^ 4 :=
    Finset.sum_nonneg fun i hi => pow_nonneg (ha i hi) 4
  have key : (N * (1 - δ)) ^ 4 ≤ (∑ i ∈ s, a i ^ 4) * S ^ 3 := by
    refine le_trans (pow_le_pow_left₀ (mul_nonneg hN hδ) h24 4) ?_
    refine le_trans (holder_four s ha hb) ?_
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ hB hSle 3) hA
  rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
  have : (2 * ∑ i ∈ s, a i ^ 4) * S ^ 3
      = 2 * ((∑ i ∈ s, a i ^ 4) * S ^ 3) := by ring
  rw [this]
  have hN4 : N ^ 4 * (1 - δ) ^ 4 = (N * (1 - δ)) ^ 4 := by ring
  rw [hN4]
  linarith [key]

/-- Falsifier control: Hölder step is vacuous/false without (24) —
zero `a` with `N(1-δ)>0` violates the conclusion, so (24) is
load-bearing. -/
theorem thm6_step_needs_24 :
    ¬ ((2 / (1 : ℝ) ^ 3) * 1 ^ 4 * (1 - 0) ^ 4
        ≤ 2 * ∑ _i ∈ Finset.range 1, (0 : ℝ) ^ 4) := by
  norm_num

end

end Green241Fourier

#print axioms Green241Fourier.lowEnergy_zero
#print axioms Green241Fourier.lemma7_lipschitz
#print axioms Green241Fourier.lemma7_const
#print axioms Green241Fourier.geom_sum_norm_le
#print axioms Green241Fourier.jordan_sin
#print axioms Green241Fourier.lemma9_of_sin
#print axioms Green241Fourier.lemma10_of_bounds
#print axioms Green241Fourier.tail_inv_sq_le
#print axioms Green241Fourier.holder_four
#print axioms Green241Fourier.thm6_energy_step
#print axioms Green241Fourier.thm6_step_needs_24
