import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

open Finset
noncomputable section
namespace Fair

private lemma exp_sq {n : ℕ} (hn : 4 ≤ n) : (n : ℝ)^2 ≤ 2^n := by
  induction n, hn using Nat.le_induction with
  | base => norm_num
  | succ n hn ih =>
    have four : (4 : ℝ) ≤ n := by exact_mod_cast hn
    rw [Nat.cast_succ, pow_succ (2 : ℝ) n]
    nlinarith

private lemma exp_all (d : ℕ) : (d : ℝ)^2 ≤ 4 * 2^d := by
  by_cases h : 4 ≤ d
  · linarith [exp_sq h, show (0 : ℝ) ≤ 2^d by positivity]
  · have small : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 := by omega
    rcases small with rfl | rfl | rfl | rfl <;> norm_num

/- Beyond width 2t, the excess times the square root of the weight
is bounded by 2 / 2^t, uniformly in the width. -/
private lemma width_bound {t w : ℕ} {p : ℝ} (hp : 0 ≤ p)
    (hc : p * 2^w ≤ 1) {δ : ℝ} (hd : 0 < δ) (he : δ * ((t:ℝ) * 2^t) = 1) :
    (w:ℝ) * Real.sqrt p ≤ 2*(t:ℝ) * (Real.sqrt p + δ) := by
  by_cases small : w ≤ 2*t
  · have e : (w:ℝ) ≤ 2*(t:ℝ) := by exact_mod_cast small
    exact mul_le_mul e (le_add_of_nonneg_right hd.le) (Real.sqrt_nonneg _) (by positivity)
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le (le_of_not_ge small)
  have sq : ((d:ℝ) * Real.sqrt p * 2^t)^2 ≤ (2:ℝ)^2 := by
    calc
      _ = (d:ℝ)^2 * p * (2^t)^2 := by
        rw [mul_pow, mul_pow, Real.sq_sqrt hp]
      _ ≤ (4 * 2^d) * p * (2^t)^2 :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (exp_all d) hp) (by positivity)
      _ = 4 * (p * 2^(2*t+d)) := by
        rw [pow_add, Nat.mul_comm 2 t, pow_mul]
        ring
      _ ≤ 4 * 1 := mul_le_mul_of_nonneg_left hc (by norm_num)
      _ = _ := by norm_num
  have hsmall : (d:ℝ) * Real.sqrt p * 2^t ≤ 2 := le_of_sq_le_sq sq (by norm_num)
  have gap : (d:ℝ) * Real.sqrt p ≤ 2 * (t:ℝ) * δ := by
    apply le_of_mul_le_mul_right _ (by positivity : (0:ℝ) < 2^t)
    linarith only [he,hsmall]
  rw [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
  linarith only [gap]

/- Charge each incidence p/(√p+δ). The saved t p per input pays
for the uniform allowance δ per variable. -/
private lemma column_budget {t w : ℕ} (ht : 16 ≤ t) {p : ℝ} (hp : 0 ≤ p)
    (hp1 : p ≤ 1) (hc : p * 2^w ≤ 1) {δ : ℝ} (hd : 0 < δ)
    (he : δ * ((t:ℝ) * 2^t) = 1) :
    (w:ℝ) * (p / (Real.sqrt p + δ)) + (t:ℝ) * p ≤
      (2*(t:ℝ)+1) * Real.sqrt p := by
  have pos : 0 < Real.sqrt p + δ := by positivity
  have r := Real.sqrt_nonneg p
  by_cases h : w ≤ t
  · have charge : p / (Real.sqrt p + δ) ≤ Real.sqrt p := by
      apply (div_le_iff₀ pos).mpr
      nlinarith only [Real.sq_sqrt hp, mul_nonneg r hd.le]
    have mass : p ≤ Real.sqrt p := Real.le_sqrt_of_sq_le (by nlinarith)
    have le : (w:ℝ) ≤ t := by exact_mod_cast h
    have one := mul_le_mul le charge (div_nonneg hp pos.le) (by positivity)
    have two := mul_le_mul_of_nonneg_left mass (show 0 ≤ (t:ℝ) by positivity)
    linarith only [one, two, r]
  · have e : (t:ℝ)^2 ≤ 2^w :=
      (exp_sq (show 4 ≤ t by omega)).trans
        (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (le_of_not_ge h))
    have a : (t:ℝ) * Real.sqrt p ≤ 1 := by
      apply le_of_sq_le_sq _ (by norm_num)
      rw [mul_pow, Real.sq_sqrt hp, one_pow, mul_comm]
      exact (mul_le_mul_of_nonneg_left e hp).trans hc
    have one : (t:ℝ) * p ≤ Real.sqrt p := by
      have z := mul_le_mul_of_nonneg_right a r
      rw [mul_assoc, Real.mul_self_sqrt hp, one_mul] at z
      exact z
    have two : (w:ℝ) * (p / (Real.sqrt p + δ)) ≤ 2*(t:ℝ) * Real.sqrt p := by
      rw [← mul_div_assoc]
      apply (div_le_iff₀ pos).mpr
      have z := mul_le_mul_of_nonneg_right (width_bound hp hc hd he) r
      rw [mul_assoc, Real.mul_self_sqrt hp] at z
      linarith only [z]
    linarith only [one,two]

private lemma row_budget {V C : Type} [Fintype C] [DecidableEq V]
    (S : C → Finset V) (p : C → ℝ) (hp : ∀ i, 0 ≤ p i)
    {δ : ℝ} (hd : 0 < δ) (v : V) :
    Real.sqrt (∑ i : C, if v ∈ S i then p i else 0) ≤
      δ + ∑ i : C, if v ∈ S i then p i / (Real.sqrt (p i) + δ) else 0 := by
  let q (i : C) : ℝ := if v ∈ S i then p i else 0
  let c (i : C) : ℝ := if v ∈ S i then p i / (Real.sqrt (p i) + δ) else 0
  have hq (i : C) : 0 ≤ q i := by
    unfold q
    split
    · exact hp i
    · exact le_rfl
  let r := Real.sqrt (∑ i, q i)
  have hr : 0 ≤ r := Real.sqrt_nonneg _
  have each (i : C) : q i ≤ c i * (r + δ) := by
    by_cases a : v ∈ S i
    · have qr : p i ≤ ∑ j, q j := by
        have e : q i ≤ ∑ j, q j :=
          single_le_sum (f := q) (fun j _ => hq j) (mem_univ i)
        simpa only [q, ite_eq_left a] using e
      have pos : 0 < Real.sqrt (p i) + δ := by positivity
      simp only [q, c, ite_eq_left a]
      calc
        _ = p i / (Real.sqrt (p i) + δ) * (Real.sqrt (p i) + δ) :=
          (div_mul_cancel₀ _ pos.ne').symm
        _ ≤ _ := mul_le_mul_of_nonneg_left (add_le_add (Real.sqrt_le_sqrt qr) le_rfl)
          (div_nonneg (hp i) pos.le)
    · simp [q, c, a]
  have e : r^2 ≤ (∑ i, c i) * (r + δ) := by
    rw [sum_mul]
    exact (Real.sq_sqrt (sum_nonneg fun i _ => hq i)).le.trans
      (sum_le_sum fun i _ => each i)
  change r ≤ δ + ∑ i, c i
  apply le_of_mul_le_mul_right _ (show 0 < r + δ by positivity)
  nlinarith only [e, sq_nonneg δ, mul_nonneg hr hd.le]

theorem sharpUpper {V C : Type} [Fintype V] [Fintype C] [DecidableEq V]
    (S : C → Finset V) (p : C → ℝ) (hp : ∀ i, 0 ≤ p i) (hs : ∑ i, p i = 1)
    (hc : ∀ i, p i * 2 ^ (S i).card ≤ 1) (t : ℕ) (ht : 16 ≤ t)
    (hn : Fintype.card V ≤ t^2 * 2^t) :
    1 + (∑ v : V, Real.sqrt (∑ i : C, if v ∈ S i then p i else 0)) ≤
      (2*(t:ℝ)+2) * (∑ i, Real.sqrt (p i)) := by
  have ht0 : 0 < t := by omega
  let δ := 1 / ((t:ℝ) * 2^t)
  have hd : 0 < δ := by unfold δ; positivity
  have he : δ * ((t:ℝ) * 2^t) = 1 := div_mul_cancel₀ _ (by positivity)
  have hi1 (i : C) : p i ≤ 1 :=
    (single_le_sum (f := p) (fun j _ => hp j) (mem_univ i)).trans hs.le
  have mass : 1 ≤ ∑ i, Real.sqrt (p i) := by
    rw [← hs]
    apply sum_le_sum
    intro i _
    exact Real.le_sqrt_of_sq_le (by nlinarith [hp i,hi1 i])
  have flat : (∑ _v : V, δ) ≤ t := by
    rw [sum_const, card_univ, nsmul_eq_mul]
    have hn' : (Fintype.card V : ℝ) ≤ (t:ℝ)^2 * 2^t := by exact_mod_cast hn
    calc
      _ ≤ (t:ℝ)^2 * 2^t * δ := mul_le_mul_of_nonneg_right hn' hd.le
      _ = (t:ℝ) * (δ * ((t:ℝ) * 2^t)) := by ring
      _ = _ := by rw [he, mul_one]
  have col (i : C) :
      (∑ v : V, if v ∈ S i then p i / (Real.sqrt (p i) + δ) else 0) + (t:ℝ) * p i ≤
        (2*(t:ℝ)+1) * Real.sqrt (p i) := by
    rw [sum_ite_mem, univ_inter, sum_const, nsmul_eq_mul]
    exact column_budget ht (hp i) (hi1 i) (hc i) hd he
  have rows := sum_le_sum (s := univ) (fun v _ => row_budget S p hp hd v)
  rw [sum_add_distrib, sum_comm (s := univ) (t := univ)] at rows
  have cols := sum_le_sum (s := univ) (fun i _ => col i)
  rw [sum_add_distrib, ← mul_sum, ← mul_sum, hs, mul_one] at cols
  linarith only [flat, rows, cols, mass]

end Fair
