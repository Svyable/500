/-
Copyright (c) 2026 Sven Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Ported from Svyable/500 #470 at 95508fe9e9b162394536cbb167a2fe36cf6b8a01.
-/
module

public import Classification

@[expose] public noncomputable section
/-!
# Romanoff along sparse exponent sets

`sparseRomanoff`: for any set `K` of exponents below `log₂ X`, the numbers
`2^k + p` with `k ∈ K` and `p` prime fill at least `c · (|K| / log₂ X) · X`
of `(X, 2X]`, with `c` independent of `K`. This is the linear-in-density form
of Romanoff's theorem restricted to `K`; it is `manyThinLinear` with the
progression condition dropped. The input is the classical restricted second
moment (Romanoff; Erdős–Turán for the singular-series average), via
`rowEnergy`.

`sparseDensity`: if `A` has lower density at least `δ` among exponents, then
`{2^k + p : k ∈ A}` has lower density at least `c₀ · δ`.

`rootPowerRomanoff`: the case `C = 2^(r/m)` of Erdős Problem 244. Along
`k = m j` one has `⌊C^k⌋ = 2^(r j)`, so this is Romanoff for base `2^r`
(classical) read through a subsequence. It is stated with the Formal
Conjectures lower density, copied below.
-/

open Filter Finset
open scoped Classical Topology
namespace Escape

/-- Partial density, copied from Formal Conjectures (`Set.partialDensity`
with `A = univ`). -/
noncomputable def partialDensity (S : Set ℕ) (b : ℕ) : ℝ :=
  ((S ∩ Set.univ) ∩ Set.Iio b).ncard / (Set.univ ∩ Set.Iio b).ncard

/-- Lower density, copied from Formal Conjectures (`Set.lowerDensity`). -/
noncomputable def lowerDensity (S : Set ℕ) : ℝ :=
  atTop.liminf fun b : ℕ => partialDensity S b

/-- The numbers `2^k + p` with `k ∈ A` and `p` prime. -/
abbrev twoPowerShifts (A : Set ℕ) : Set ℕ :=
  {n | ∃ k ∈ A, ∃ p : ℕ, p.Prime ∧ n = 2^k + p}

theorem sparseRomanoff :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ X : ℕ in atTop, ∀ K : Finset ℕ, K ⊆ Ico 1 (Nat.log 2 X) →
      c * K.card * X ≤
        (((Ioc X (2*X)).filter fun n => express K n).card : ℝ) * Nat.log 2 X := by
  obtain ⟨L, _, c, hc, H⟩ := manyThinLinear rowEnergy supply 1 one_pos
  refine ⟨c, hc, ?_⟩
  filter_upwards [H, eventually_ge_atTop 2] with X hx hx2
  intro K hK
  have hj : 0 < (Nat.log 2 X : ℝ) := by
    exact_mod_cast (show 1 ≤ Nat.log 2 X from Nat.le_log_of_pow_le (by decide) (by simpa))
  have h1 := hx K hK (K.card / Nat.log 2 X) (by positivity)
    (le_of_eq (div_mul_cancel₀ _ hj.ne'))
  have hT : ((targets 1 L X K).card : ℝ) ≤
      (((Ioc X (2*X)).filter fun n => express K n).card : ℝ) := by
    exact_mod_cast card_le_card fun n hn => by
      simp only [targets, mem_filter] at hn ⊢
      exact ⟨hn.1, hn.2.1⟩
  have h2 : c * K.card * X / Nat.log 2 X ≤
      (((Ioc X (2*X)).filter fun n => express K n).card : ℝ) := by
    calc c * K.card * X / Nat.log 2 X = c * (K.card / Nat.log 2 X) * X := by ring
      _ ≤ _ := h1.trans hT
  exact (div_le_iff₀ hj).mp h2

theorem sparseDensity :
    ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ A : Set ℕ, ∀ δ : ℝ, 0 < δ →
      (∀ᶠ J : ℕ in atTop, δ * J ≤ ((Ico 1 J).filter (· ∈ A)).card) →
      ∀ᶠ N : ℕ in atTop, c₀ * δ * N ≤ ((range N).filter (· ∈ twoPowerShifts A)).card := by
  obtain ⟨c, hc, H⟩ := sparseRomanoff
  refine ⟨c / 4, by positivity, ?_⟩
  intro A δ hδ hA
  have tX : Tendsto (fun N : ℕ => (N - 1) / 2) atTop atTop :=
    tendsto_atTop_atTop.mpr fun b => ⟨2 * b + 1, fun a ha => by omega⟩
  have tL : Tendsto (fun X : ℕ => Nat.log 2 X) atTop atTop :=
    tendsto_atTop_atTop.mpr fun b => ⟨2 ^ b, fun a ha => Nat.le_log_of_pow_le (by decide) ha⟩
  have H' := (tL.eventually hA).and (H.and (eventually_ge_atTop 2))
  filter_upwards [tX.eventually H', eventually_ge_atTop 6] with N hN hN6
  obtain ⟨hd, hx, hx2⟩ := hN
  generalize hXe : (N - 1) / 2 = X at hd hx hx2
  have hj : 0 < (Nat.log 2 X : ℝ) := by
    exact_mod_cast (show 1 ≤ Nat.log 2 X from Nat.le_log_of_pow_le (by decide) (by simpa))
  have hX0 : (0 : ℝ) ≤ X := Nat.cast_nonneg _
  have h1 := hx ((Ico 1 (Nat.log 2 X)).filter (· ∈ A)) (filter_subset _ _)
  have hsub : (Ioc X (2*X)).filter (fun n => express ((Ico 1 (Nat.log 2 X)).filter (· ∈ A)) n)
      ⊆ (range N).filter (· ∈ twoPowerShifts A) := by
    intro n hn
    obtain ⟨hI, k, hk, p, hp, e⟩ := mem_filter.mp hn
    have hup := (mem_Ioc.mp hI).2
    exact mem_filter.mpr ⟨mem_range.mpr (by omega), k, (mem_filter.mp hk).2, p, hp, e⟩
  have q1 : c * (δ * Nat.log 2 X) * X ≤
      c * (((Ico 1 (Nat.log 2 X)).filter (· ∈ A)).card : ℝ) * X :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hd hc.le) hX0
  have q2 : (((Ioc X (2*X)).filter
      (fun n => express ((Ico 1 (Nat.log 2 X)).filter (· ∈ A)) n)).card : ℝ) ≤
      ((range N).filter (· ∈ twoPowerShifts A)).card := by
    exact_mod_cast card_le_card hsub
  have q3 := mul_le_mul_of_nonneg_right q2 hj.le
  have hq : c * δ * X * Nat.log 2 X ≤
      ((range N).filter (· ∈ twoPowerShifts A)).card * (Nat.log 2 X : ℝ) := by
    linarith [q1, h1, q3]
  have hfin := le_of_mul_le_mul_right hq hj
  have hN4 : (N : ℝ) ≤ 4 * X := by exact_mod_cast (show N ≤ 4 * X by omega)
  have q4 := mul_le_mul_of_nonneg_left hN4 (by positivity : (0 : ℝ) ≤ c / 4 * δ)
  exact (show c / 4 * δ * N ≤ c * δ * X by linarith [q4]).trans hfin

/-- A set whose initial counts are eventually at least `c N` has positive
lower density, in the Formal Conjectures sense. -/
theorem lowerDensity_pos_of_count (S : Set ℕ) (c : ℝ) (hc : 0 < c)
    (h : ∀ᶠ N : ℕ in atTop, c * N ≤ ((range N).filter (· ∈ S)).card) :
    0 < lowerDensity S := by
  have e : ∀ b, partialDensity S b = ((range b).filter (· ∈ S)).card / b := by
    intro b
    have e1 : (S ∩ Set.univ) ∩ Set.Iio b = ↑((range b).filter (· ∈ S)) := by
      ext n; simp [and_comm]
    have e2 : Set.Iio b = (↑(range b) : Set ℕ) := by
      ext n; simp
    rw [partialDensity, e1, Set.ncard_coe_finset, Set.univ_inter, e2,
      Set.ncard_coe_finset, card_range]
  have hb : ∀ b, partialDensity S b ≤ 1 := by
    intro b
    rw [e]
    apply div_le_one_of_le₀ _ (Nat.cast_nonneg _)
    exact_mod_cast (card_filter_le _ _).trans (card_range b).le
  refine lt_of_lt_of_le hc (le_liminf_of_le (isCoboundedUnder_ge_of_le atTop hb) ?_)
  filter_upwards [h, eventually_ge_atTop 1] with N hN hN1
  rw [e]
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN1
  exact (le_div_iff₀ hN0).mpr hN

/-- Romanoff for `C = 2^(r/m)`: the integers `p + ⌊C^k⌋` have positive lower
density. Statement shape of `erdos_244` with `C` restricted to rational powers
of two. -/
theorem rootPowerRomanoff (r m : ℕ) (hr : 0 < r) (hm : 0 < m) (C : ℝ)
    (hC : C = (2 : ℝ) ^ ((r : ℝ) / m)) :
    0 < lowerDensity { p + ⌊C ^ k⌋₊ | (p) (k) (_ : p.Prime) } := by
  obtain ⟨c₀, hc₀, H⟩ := sparseDensity
  have hm' : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
  have hpow : ∀ j : ℕ, ⌊C ^ (m * j)⌋₊ = 2 ^ (r * j) := by
    intro j
    have : C ^ (m * j) = ((2 ^ (r * j) : ℕ) : ℝ) := by
      rw [hC, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
      rw [show (r : ℝ) / m * ((m * j : ℕ) : ℝ) = ((r * j : ℕ) : ℝ) by
        push_cast
        rw [div_mul_eq_mul_div, div_eq_iff hm']
        ring]
      rw [Real.rpow_natCast]
      norm_cast
    rw [this, Nat.floor_natCast]
  obtain ⟨A, hAdef⟩ : ∃ A : Set ℕ, A = {k | r ∣ k} := ⟨_, rfl⟩
  have hA : ∀ᶠ J : ℕ in atTop, (1 / (4 * r) : ℝ) * J ≤ ((Ico 1 J).filter (· ∈ A)).card := by
    filter_upwards [eventually_ge_atTop (4 * r)] with J hJ
    have himg : (Ico 1 (J / r)).image (fun i => r * i) ⊆ (Ico 1 J).filter (· ∈ A) := by
      intro x hx
      obtain ⟨i, hi, rfl⟩ := mem_image.mp hx
      obtain ⟨h1, h2⟩ := mem_Ico.mp hi
      refine mem_filter.mpr ⟨mem_Ico.mpr ⟨Nat.mul_pos hr h1, ?_⟩, ?_⟩
      · calc r * i < r * (J / r) := Nat.mul_lt_mul_of_pos_left h2 hr
          _ ≤ J := Nat.mul_div_le J r
      · rw [hAdef]
        exact dvd_mul_right r i
    have hcard : J / r - 1 ≤ ((Ico 1 J).filter (· ∈ A)).card := by
      have := card_le_card himg
      rw [card_image_of_injective _ (fun a b h => Nat.eq_of_mul_eq_mul_left hr h),
        Nat.card_Ico] at this
      exact this
    have hdm : J ≤ r * (J / r) + r := by
      have := Nat.div_add_mod J r
      have := Nat.mod_lt J hr
      linarith
    have hq : 4 ≤ J / r := (Nat.le_div_iff_mul_le hr).mpr (by linarith)
    obtain ⟨t, ht⟩ : ∃ t, J / r = t + 1 := ⟨J / r - 1, by omega⟩
    have ht3 : 3 ≤ t := by omega
    rw [ht] at hdm hcard
    have hcard' : t ≤ ((Ico 1 J).filter (· ∈ A)).card := by simpa using hcard
    have hnat : J ≤ 4 * r * t := by nlinarith [Nat.mul_le_mul_left r ht3]
    have hr0 : (0 : ℝ) < 4 * r := by positivity
    rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ hr0]
    have h3 : (J : ℝ) ≤ 4 * r * t := by exact_mod_cast hnat
    have h4 : (t : ℝ) ≤ ((Ico 1 J).filter (· ∈ A)).card := by exact_mod_cast hcard'
    nlinarith [mul_le_mul_of_nonneg_left h4 hr0.le]
  have hcount := H A (1 / (4 * r)) (by positivity) hA
  refine lowerDensity_pos_of_count _ (c₀ * (1 / (4 * r))) (by positivity) ?_
  filter_upwards [hcount] with N hN
  refine hN.trans ?_
  exact_mod_cast card_le_card fun n hn => by
    obtain ⟨hn1, k, hk, p, hp, e⟩ := mem_filter.mp hn
    rw [hAdef] at hk
    obtain ⟨j, rfl⟩ := hk
    refine mem_filter.mpr ⟨hn1, p, m * j, hp, ?_⟩
    rw [hpow, e, Nat.add_comm]

end Escape

#print axioms Escape.sparseRomanoff
#print axioms Escape.sparseDensity
#print axioms Escape.lowerDensity_pos_of_count
#print axioms Escape.rootPowerRomanoff
