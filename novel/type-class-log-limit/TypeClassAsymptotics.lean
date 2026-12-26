import Mathlib.Analysis.SpecialFunctions.Stirling
import Mathlib.Data.Nat.Choose.Multinomial
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! The logarithmic multinomial type-count limit from native Stirling.
Classical asymptotics; no new exponent claim without a problem-specific lift. -/

open scoped Topology BigOperators
open Filter Nat

namespace TypeClassAsymptotics

noncomputable def factorialError (n : ℕ) : ℝ :=
  Real.log (n ! : ℝ) - (n : ℝ) * Real.log n + n

theorem factorialError_div_tendsto :
    Tendsto (fun n : ℕ => factorialError n / n) atTop (𝓝 0) := by
  have hs : Tendsto (fun n => Real.log (Stirling.stirlingSeq n)) atTop
      (𝓝 (Real.log (Real.sqrt Real.pi))) :=
    (Real.continuousAt_log (by positivity)).tendsto.comp Stirling.tendsto_stirlingSeq_sqrt_pi
  have hn : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hs' := hs.div_atTop hn
  have hlreal : Tendsto (fun x : ℝ => Real.log x / x) atTop (𝓝 0) := by
    simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
  have hl : Tendsto (fun n : ℕ => Real.log n / n) atTop (𝓝 0) := hlreal.comp hn
  have hc := Filter.Tendsto.const_div_atTop hn (Real.log 2)
  have hl2 : Tendsto (fun n : ℕ => (1 / 2 : ℝ) * (Real.log 2 / n + Real.log n / n))
      atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := (1 / 2 : ℝ))).mul (hc.add hl)
  have h : Tendsto (fun n : ℕ => Real.log (Stirling.stirlingSeq n) / n +
      (1 / 2 : ℝ) * (Real.log 2 / n + Real.log n / n)) atTop (𝓝 0) := by
    simpa using hs'.add hl2
  apply h.congr'
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn'
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hn')
  rw [factorialError, Stirling.log_stirlingSeq_formula, Real.log_div hn0 (Real.exp_ne_zero _),
    Real.log_exp, Real.log_mul two_ne_zero hn0]
  ring

theorem scaled_error_tendsto (c : ℕ) :
    Tendsto (fun n : ℕ => factorialError (c * n) / n) atTop (𝓝 0) := by
  by_cases hc : c = 0
  · simp [hc, factorialError]
  have hc' : 0 < c := Nat.pos_of_ne_zero hc
  have hcn : Tendsto (fun n : ℕ => c * n) atTop atTop := by
    apply tendsto_atTop_mono (fun n => ?_) tendsto_id
    simpa using Nat.mul_le_mul_right n hc'
  have h := (tendsto_const_nhds (x := (c : ℝ))).mul
    (factorialError_div_tendsto.comp hcn)
  simp only [mul_zero] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
  have hc0 : (c : ℝ) ≠ 0 := by exact_mod_cast hc
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hn)
  change (c : ℝ) * (factorialError (c*n) / ↑(c*n)) = factorialError (c*n) / ↑n
  push_cast
  field_simp

theorem log_mul_expand (c n : ℕ) :
    (↑(c*n) : ℝ) * Real.log (c*n : ℕ) =
      (n : ℝ) * ((c : ℝ) * Real.log c) + (c : ℝ) * n * Real.log n := by
  by_cases hc : c = 0
  · simp [hc]
  by_cases hn : n = 0
  · simp [hn]
  have hc0 : (c : ℝ) ≠ 0 := by exact_mod_cast hc
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast hn
  push_cast
  rw [Real.log_mul hc0 hn0]
  ring

variable {A : Type*} [Fintype A]

noncomputable def cost (c : A → ℕ) : ℝ :=
  (↑(∑ a, c a) : ℝ) * Real.log (∑ a, c a : ℕ) - ∑ a, (c a : ℝ) * Real.log (c a)

theorem log_multinomial (c : A → ℕ) :
    Real.log (Nat.multinomial Finset.univ c : ℝ) =
      Real.log ((∑ a, c a)! : ℝ) - ∑ a, Real.log ((c a)! : ℝ) := by
  have hn := Nat.multinomial_spec (s := Finset.univ) (f := c)
  have h : (∏ a, ((c a)! : ℝ)) * (Nat.multinomial Finset.univ c : ℝ) =
      ((∑ a, c a)! : ℝ) := by exact_mod_cast hn
  have hprod : (∏ a, ((c a)! : ℝ)) ≠ 0 := by positivity
  have hm : (Nat.multinomial Finset.univ c : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.ne_of_gt (Nat.multinomial_pos (s := Finset.univ) (f := c)))
  have hl := congrArg Real.log h
  rw [Real.log_mul hprod hm, Real.log_prod (fun a _ => by positivity)] at hl
  linarith

theorem scaled_log_multinomial_identity (c : A → ℕ) (n : ℕ) :
    Real.log (Nat.multinomial Finset.univ (fun a => c a * n) : ℝ) =
      (n : ℝ) * cost c + factorialError ((∑ a, c a) * n) - ∑ a, factorialError (c a * n) := by
  rw [log_multinomial, ← Finset.sum_mul]
  have hf (k : ℕ) : Real.log ((k*n)! : ℝ) = (n : ℝ) * ((k : ℝ) * Real.log k) +
      (k : ℝ) * n * Real.log n - (k : ℝ) * n + factorialError (k*n) := by
    unfold factorialError
    rw [log_mul_expand, Nat.cast_mul]
    ring
  simp_rw [hf]
  unfold cost
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
    ← Finset.sum_mul, ← Finset.sum_mul, ← Nat.cast_sum]
  ring

theorem tendsto_log_multinomial (c : A → ℕ) :
    Tendsto (fun n : ℕ => Real.log (Nat.multinomial Finset.univ (fun a => c a*n) : ℝ) / n)
      atTop (𝓝 (cost c)) := by
  have hs : Tendsto (fun n : ℕ => ∑ a, factorialError (c a*n) / n) atTop (𝓝 0) := by
    simpa using tendsto_finsetSum Finset.univ (fun a _ => scaled_error_tendsto (c a))
  have h : Tendsto (fun n : ℕ => cost c + factorialError ((∑ a, c a)*n) / n -
      ∑ a, factorialError (c a*n) / n) atTop (𝓝 (cost c)) := by
    simpa using (tendsto_const_nhds.add (scaled_error_tendsto (∑ a, c a))).sub hs
  apply h.congr'
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hn)
  rw [scaled_log_multinomial_identity, ← Finset.sum_div, sub_div, add_div]
  field_simp

/-- Equivalent entropy numerator, valid also for zero counts and zero total. -/
theorem cost_eq_logRatio (c : A → ℕ) :
    cost c = ∑ a, (c a : ℝ) * Real.log ((↑(∑ b, c b) : ℝ) / (c a : ℝ)) := by
  unfold cost
  have hm : (↑(∑ b, c b) : ℝ) * Real.log (↑(∑ b, c b) : ℝ) =
      ∑ a, (c a : ℝ) * Real.log (↑(∑ b, c b) : ℝ) := by
    rw [← Finset.sum_mul, Nat.cast_sum]
  rw [hm, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  by_cases ha : c a = 0
  · simp [ha]
  have ha0 : (c a : ℝ) ≠ 0 := by exact_mod_cast ha
  have hle : c a ≤ ∑ b, c b := Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ a)
  have hpos : 0 < ∑ b, c b := (Nat.pos_of_ne_zero ha).trans_le hle
  have hC0 : (↑(∑ b, c b) : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hpos)
  rw [Real.log_div hC0 ha0]
  ring

theorem cost_zero : cost (fun _ : A => 0) = 0 := by simp [cost]

theorem cost_binary : cost (fun _ : Fin 2 => 1) = 2 * Real.log 2 := by
  simp [cost, Fin.sum_univ_two]

#print axioms cost_eq_logRatio
#print axioms cost_zero
#print axioms cost_binary
#print axioms factorialError_div_tendsto
#print axioms scaled_error_tendsto
#print axioms log_mul_expand
#print axioms log_multinomial
#print axioms scaled_log_multinomial_identity
#print axioms tendsto_log_multinomial
end TypeClassAsymptotics
