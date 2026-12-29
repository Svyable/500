/-
Copyright 2026 The Formal Conjectures Authors (least-prime carrier and utility).
Copyright 2026 Sven Hardy Benson (formalization).
SPDX-License-Identifier: Apache-2.0
Source statement: FormalConjectures/ErdosProblems/457.lean, 81b9ece3370fcb843744d41c74fa69ae8a125ac4.
-/
module
public import Mathlib.NumberTheory.LSeries.WeakPNT
public import Mathlib.Data.Nat.Prime.Infinite
public import Mathlib.Algebra.BigOperators.Associated
import Mathlib.Tactic

/-!
# Native proof of the Erdős 457 upper-bound variant

Identical proof bodies to the independently verified Svyable/500 source
714fa5781b07c4c11240c36ba5700446b9b81785, with module visibility and declaration naming
adapted for Comparator. The native Mathlib primorial PNT closes the analytic input.
-/

@[expose] public section

open Filter Real
open scoped Topology

/-- Exact FC utility from FormalConjecturesForMathlib/Data/Nat/Prime/Infinite.lean. -/
lemma Nat.exists_prime_not_dvd {n : ℕ} (hn : n ≠ 0) : ∃ p, p.Prime ∧ ¬p ∣ n := by
  let ⟨p, hnp, hp⟩ := (n + 1).exists_infinite_primes
  exact ⟨p, hp, not_dvd_of_pos_of_lt (by lia) (by lia)⟩

namespace Erdos457

/-- Exact FC carrier: the least prime not dividing the interval product. -/
noncomputable abbrev q (n : ℕ) (k : ℝ) : ℕ :=
    Nat.find (Nat.exists_prime_not_dvd (n := ∏ i ∈ Finset.Icc 1 ⌊k⌋₊, (n + i))
      (Finset.prod_ne_zero_iff.2 fun a ha => by aesop))

noncomputable def intervalProduct (n : ℕ) (k : ℝ) : ℕ :=
  ∏ i ∈ Finset.Icc 1 ⌊k⌋₊, (n+i)

theorem intervalProduct_ne_zero (n : ℕ) (k : ℝ) : intervalProduct n k ≠ 0 := by
  unfold intervalProduct
  exact Finset.prod_ne_zero_iff.2 fun a ha => by aesop

theorem q_spec (n : ℕ) (k : ℝ) :
    (q n k).Prime ∧ ¬q n k ∣ intervalProduct n k := by
  exact Nat.find_spec (Nat.exists_prime_not_dvd
    (n := ∏ i ∈ Finset.Icc 1 ⌊k⌋₊, (n+i))
    (Finset.prod_ne_zero_iff.2 fun a ha => by aesop))

theorem dvd_of_prime_lt_q (n : ℕ) (k : ℝ) {p : ℕ} (hp : p.Prime) (hlt : p < q n k) :
    p ∣ intervalProduct n k := by
  by_contra h
  have hmin : q n k ≤ p := Nat.find_min' (Nat.exists_prime_not_dvd
    (n := ∏ i ∈ Finset.Icc 1 ⌊k⌋₊, (n+i))
    (Finset.prod_ne_zero_iff.2 fun a ha => by aesop)) ⟨hp,h⟩
  exact (not_le_of_gt hlt) hmin

theorem primorial_pred_q_dvd (n : ℕ) (k : ℝ) :
    primorial (q n k - 1) ∣ intervalProduct n k := by
  unfold primorial
  refine Finset.prod_primes_dvd _ (fun _ hp => (Finset.mem_filter.mp hp).2.prime) ?_
  intro p hp
  have hp' := Finset.mem_filter.mp hp
  have hle : p < q n k - 1 + 1 := Finset.mem_range.mp hp'.1
  exact dvd_of_prime_lt_q n k hp'.2 (by have := (q_spec n k).1.pos; omega)

theorem log_primorial_pred_q_le (n : ℕ) (k : ℝ) :
    log (primorial (q n k - 1) : ℝ) ≤ log (intervalProduct n k : ℝ) := by
  apply Real.log_le_log (by exact_mod_cast primorial_pos (q n k - 1))
  exact_mod_cast Nat.le_of_dvd (Nat.pos_of_ne_zero (intervalProduct_ne_zero n k))
    (primorial_pred_q_dvd n k)

theorem log_intervalProduct_le (n : ℕ) (hn : 2 ≤ n) :
    log (intervalProduct n (log n) : ℝ) ≤ log n * (log n + log 2) := by
  have hnpos : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hn1 : (1:ℝ) < n := by exact_mod_cast (show 1 < n by omega)
  have hL : 0 ≤ log (n:ℝ) := Real.log_nonneg hn1.le
  have hf : (⌊log (n:ℝ)⌋₊:ℝ) ≤ log n := Nat.floor_le hL
  have hLle : log (n:ℝ) ≤ n := by linarith [Real.log_le_sub_one_of_pos hnpos]
  have hprod : intervalProduct n (log n) ≤ (n + ⌊log (n:ℝ)⌋₊)^⌊log (n:ℝ)⌋₊ := by
    unfold intervalProduct
    calc
      (∏ i ∈ Finset.Icc 1 ⌊log (n:ℝ)⌋₊, (n+i)) ≤
          ∏ _i ∈ Finset.Icc 1 ⌊log (n:ℝ)⌋₊, (n+⌊log (n:ℝ)⌋₊) :=
        Finset.prod_le_prod fun i hi => Nat.add_le_add_left (Finset.mem_Icc.mp hi).2 n
      _ = _ := by simp [Nat.card_Icc]
  have hN : ((n + ⌊log (n:ℝ)⌋₊ : ℕ):ℝ) ≤ 2 * n := by
    push_cast
    linarith
  have hlogN : log ((n + ⌊log (n:ℝ)⌋₊ : ℕ):ℝ) ≤ log n + log 2 := by
    calc
      _ ≤ log (2*(n:ℝ)) := Real.log_le_log (by positivity) hN
      _ = _ := by rw [Real.log_mul (by norm_num : (2:ℝ) ≠ 0) hnpos.ne']; ring
  have hlogprod := Real.log_le_log
    (show (0:ℝ) < intervalProduct n (log n) by
      exact_mod_cast Nat.pos_of_ne_zero (intervalProduct_ne_zero n (log n)))
    (show (intervalProduct n (log n):ℝ) ≤ ((n + ⌊log (n:ℝ)⌋₊)^⌊log (n:ℝ)⌋₊ : ℕ) by
      exact_mod_cast hprod)
  rw [Nat.cast_pow, Real.log_pow] at hlogprod
  exact hlogprod.trans (mul_le_mul hf hlogN (Real.log_nonneg (by exact_mod_cast
    (show 1 ≤ n+⌊log (n:ℝ)⌋₊ by omega))) hL)

/-- The exact analytic source seam: primorial PNT gives a global linear lower bound. -/
theorem log_primorial_lower_tariff
    (hPNT : Tendsto (fun m : ℕ => log (primorial m:ℝ) / m) atTop (𝓝 1))
    {A : ℝ} (hA1 : A < 1) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ m : ℕ, A * m ≤ log (primorial m : ℝ) + D := by
  have he : ∀ᶠ m : ℕ in atTop, A < log (primorial m:ℝ) / m :=
    hPNT.eventually (Ioi_mem_nhds hA1)
  obtain ⟨K,hK⟩ := eventually_atTop.1 he
  refine ⟨(K:ℝ), Nat.cast_nonneg K, fun m => ?_⟩
  have hp : 0 ≤ log (primorial m:ℝ) := Real.log_nonneg
    (by exact_mod_cast Nat.succ_le_of_lt (primorial_pos m))
  by_cases hm : m ≤ K
  · have hm' : (m:ℝ) ≤ K := by exact_mod_cast hm
    have ht := mul_le_mul_of_nonneg_right hA1.le (Nat.cast_nonneg m : (0:ℝ) ≤ m)
    linarith
  · have hm0 : (0:ℝ) < m := by exact_mod_cast (show 0<m by omega)
    have ht := (lt_div_iff₀ hm0).1 (hK m (by omega))
    linarith

/-- All sufficiently large n satisfy the optimal PNT coefficient with any fixed slack.
Only the exact primorial PNT statement is needed. -/
theorem eventual_upper_of_primorial_pnt
    (hPNT : Tendsto (fun m : ℕ => log (primorial m:ℝ) / m) atTop (𝓝 1))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, (q n (log n):ℝ) ≤ (1+ε)*log n^2 := by
  let A : ℝ := (1+ε/2)/(1+ε)
  have hA0 : 0 < A := by dsimp [A]; positivity
  have hA1 : A < 1 := by
    dsimp [A]
    apply (div_lt_iff₀ (show 0 < 1+ε by positivity)).2
    linarith
  have hAε : A*(1+ε)=1+ε/2 := by
    dsimp [A]
    exact div_mul_cancel₀ _ (by positivity)
  obtain ⟨D,hD,hDall⟩ := log_primorial_lower_tariff hPNT hA1
  have hLt : Tendsto (fun n : ℕ => log (n:ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop (2:ℕ),
    hLt.eventually (eventually_ge_atTop (max 1 ((log 2+D+A)/(ε/2))))] with n hn hbig
  have h1 : 1 ≤ log (n:ℝ) := (le_max_left _ _).trans hbig
  have h2 : (log 2+D+A)/(ε/2) ≤ log (n:ℝ) := (le_max_right _ _).trans hbig
  have h3 := (div_le_iff₀ (show 0 < ε/2 by positivity)).mp h2
  have h4 := mul_le_mul_of_nonneg_right h3 (show 0 ≤ log (n:ℝ) by linarith)
  have h5 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ D+A by positivity)
  have hgap : log 2*log (n:ℝ)+D+A ≤ (ε/2)*log (n:ℝ)^2 := by nlinarith
  have hl := hDall (q n (log n)-1)
  have hcast : ((q n (log n)-1:ℕ):ℝ) + 1 = (q n (log n):ℝ) := by
    exact_mod_cast Nat.sub_add_cancel (q_spec n (log n)).1.one_le
  have hlog1 := log_primorial_pred_q_le n (log n)
  have hlog2 := log_intervalProduct_le n hn
  have hcast' : ((q n (log n)-1:ℕ):ℝ) = (q n (log n):ℝ)-1 := by linarith
  rw [hcast'] at hl
  have hs : A*(q n (log n):ℝ) ≤ log (n:ℝ)^2+log 2*log (n:ℝ)+D+A := by nlinarith
  have hfin : A*(q n (log n):ℝ) ≤ A*((1+ε)*log (n:ℝ)^2) := by
    rw [← mul_assoc, hAε]
    nlinarith
  by_contra! h
  exact (not_lt_of_ge hfin) (mul_lt_mul_of_pos_left h hA0)

/-- Actual native Mathlib PNT, not an external imported hypothesis. -/
theorem eventual_upper {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, (q n (log n):ℝ) ≤ (1+ε)*log n^2 :=
  eventual_upper_of_primorial_pnt Nat.tendsto_log_primorial_div_atTop hε

/-- Exact FC upper-bound proposition with its existential little-o error. -/
theorem erdos_457.variants.upper : ∃ error : ℕ → ℝ,
    error =o[Filter.atTop] (fun _ ↦ (1 : ℝ)) ∧ ∀ᶠ n in Filter.atTop,
      (q n (Real.log n) : ℝ) ≤ (1 + error n) * Real.log n ^ 2 := by
  let E : ℕ → ℝ := fun n => max 0 ((q n (log n):ℝ)/log n^2-1)
  have hE : Tendsto E atTop (𝓝 0) := by
    apply Metric.tendsto_nhds.2
    intro ε hε
    filter_upwards [eventual_upper (show 0 < ε/2 by positivity), eventually_gt_atTop (1:ℕ)] with n hn hn1
    have hL : 0 < log (n:ℝ) := Real.log_pos (by exact_mod_cast hn1)
    have hr := (div_le_iff₀ (show 0 < log (n:ℝ)^2 by positivity)).mpr hn
    rw [Real.dist_eq, sub_zero]
    change |max 0 ((q n (log n):ℝ)/log n^2-1)| < ε
    rw [abs_of_nonneg (le_max_left _ _)]
    exact max_lt hε (by linarith)
  refine ⟨E, (Asymptotics.isLittleO_one_iff ℝ).2 hE, ?_⟩
  filter_upwards [eventually_gt_atTop (1:ℕ)] with n hn
  have hL : 0 < log (n:ℝ) := Real.log_pos (by exact_mod_cast hn)
  apply (div_le_iff₀ (show 0 < log (n:ℝ)^2 by positivity)).mp
  have h := le_max_right 0 ((q n (log n):ℝ)/log n^2-1)
  change (q n (log n):ℝ)/log n^2 -1 ≤ E n at h
  linarith

-- Boundary control: 5 and 6 multiply to 30; all primes below 7 divide it,
-- but including 7 in the primorial invalidates the divisibility bound.
example : primorial (7-1) ∣ (∏ i ∈ Finset.Icc 1 2, (4+i)) := by decide
example : ¬ primorial 7 ∣ (∏ i ∈ Finset.Icc 1 2, (4+i)) := by decide

#print axioms q_spec
#print axioms dvd_of_prime_lt_q
#print axioms primorial_pred_q_dvd
#print axioms log_primorial_pred_q_le
#print axioms log_intervalProduct_le
#print axioms log_primorial_lower_tariff
#print axioms eventual_upper_of_primorial_pnt
#print axioms eventual_upper
#print axioms erdos_457.variants.upper

end Erdos457
