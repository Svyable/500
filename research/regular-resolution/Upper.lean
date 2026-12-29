import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

open Finset
noncomputable section
namespace Fair

/- Once the support exceeds the cutoff, the exponential penalty beats
its squared width, with no asymptotic estimates. -/
private lemma grow {t w : ℕ} (ht : 3 ≤ t) (hw : t ≤ w) :
    (w : ℝ)^2 * 2^t ≤ (t : ℝ)^2 * 2^w := by
  induction w, hw using Nat.le_induction with
  | base => exact le_rfl
  | succ w hw ih =>
    have three : (3 : ℝ) ≤ w := by exact_mod_cast ht.trans hw
    have step : ((w : ℝ) + 1)^2 ≤ (w : ℝ)^2 * 2 := by nlinarith
    rw [Nat.cast_succ, pow_succ (2 : ℝ) w]
    calc
      _ ≤ ((w : ℝ)^2 * 2) * 2^t := mul_le_mul_of_nonneg_right step (by positivity)
      _ = ((w : ℝ)^2 * 2^t) * 2 := by ring
      _ ≤ ((t : ℝ)^2 * 2^w) * 2 := mul_le_mul_of_nonneg_right ih (by positivity)
      _ = _ := by ring

private def charge (h w : ℕ) (p : ℝ) : ℝ :=
  if w ≤ 2*h+2 then Real.sqrt p else p * 2^h

private lemma charge_nonneg {h w : ℕ} {p : ℝ} (hp : 0 ≤ p) :
    0 ≤ charge h w p := by
  unfold charge
  split <;> positivity

private lemma total_charge {h w : ℕ} {p : ℝ} (hp : 0 ≤ p)
    (hc : p * 2^w ≤ 1) (hw : w ≤ 2^h) :
    (w : ℝ) * charge h w p ≤ (2*(h:ℝ)+2) * Real.sqrt p := by
  unfold charge
  split
  next hsmall =>
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hsmall) (Real.sqrt_nonneg _)
  next hlarge =>
    have ht : 3 ≤ 2*h+2 := by
      by_cases hz : h = 0
      · subst h
        simp at hw
        omega
      · omega
    have s := grow ht (le_of_not_ge hlarge)
    have d : (w : ℝ)^2 * (2^h)^2 ≤ (2*(h:ℝ)+2)^2 * 2^w := by
      have sub : (2 : ℝ)^(h*2) ≤ 2^(2*h+2) := by
        rw [Nat.mul_comm h 2, pow_add]
        nlinarith [show (0 : ℝ) ≤ 2^(2*h) by positivity]
      rw [← pow_mul]
      apply (mul_le_mul_of_nonneg_left sub (sq_nonneg (w:ℝ))).trans
      simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] using s
    have key : ((w : ℝ) * (p * 2^h))^2 ≤ ((2*(h:ℝ)+2) * Real.sqrt p)^2 := by
      calc
        _ = ((w : ℝ)^2 * (2^h)^2) * p^2 := by ring
        _ ≤ ((2*(h:ℝ)+2)^2 * 2^w) * p^2 :=
          mul_le_mul_of_nonneg_right d (sq_nonneg p)
        _ = ((2*(h:ℝ)+2)^2 * p) * (p * 2^w) := by ring
        _ ≤ ((2*(h:ℝ)+2)^2 * p) * 1 := mul_le_mul_of_nonneg_left hc (by positivity)
        _ = _ := by rw [mul_one, mul_pow _ (Real.sqrt p), Real.sq_sqrt hp]
    exact le_of_sq_le_sq key (by positivity)

/- A light row uses the flat allowance 2^(-h). Otherwise normalize
the incidence weights by the row norm and bound the individual shares. -/
private lemma row_bound {V C : Type} [Fintype C] [DecidableEq V]
    (S : C → Finset V) (p : C → ℝ) (hp : ∀ i, 0 ≤ p i)
    (h : ℕ) (v : V) :
    Real.sqrt (∑ i : C, if v ∈ S i then p i else 0) ≤
      1 / (2 : ℝ)^h + ∑ i : C, if v ∈ S i then charge h (S i).card (p i) else 0 := by
  let q (i : C) : ℝ := if v ∈ S i then p i else 0
  let c (i : C) : ℝ := if v ∈ S i then charge h (S i).card (p i) else 0
  have hq (i : C) : 0 ≤ q i := by
    unfold q
    split
    · exact hp i
    · exact le_rfl
  have hc (i : C) : 0 ≤ c i := by
    unfold c
    split
    · exact charge_nonneg (hp i)
    · exact le_rfl
  let r := Real.sqrt (∑ i, q i)
  change r ≤ 1 / (2 : ℝ)^h + ∑ i, c i
  by_cases small : r ≤ 1 / (2 : ℝ)^h
  · exact small.trans (le_add_of_nonneg_right (sum_nonneg fun i _ => hc i))
  have big := lt_of_not_ge small
  have hr : 0 < r := lt_trans (by positivity) big
  have hd : 1 ≤ (2 : ℝ)^h * r := by
    rw [mul_comm]
    exact ((div_lt_iff₀ (by positivity : (0:ℝ) < 2^h)).mp big).le
  have each (i : C) : q i ≤ c i * r := by
    by_cases a : v ∈ S i
    · have qr : p i ≤ ∑ j, q j := by
        have e : q i ≤ ∑ j, q j :=
          single_le_sum (f := q) (fun j _ => hq j) (mem_univ i)
        simpa only [q, ite_eq_left a] using e
      simp only [q, c, ite_eq_left a, charge]
      split
      · calc
          _ = Real.sqrt (p i) * Real.sqrt (p i) := (Real.mul_self_sqrt (hp i)).symm
          _ ≤ _ := mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt qr) (Real.sqrt_nonneg _)
      · rw [mul_assoc]
        exact le_mul_of_one_le_right (hp i) hd
    · simp [q, c, a]
  apply le_trans _ (le_add_of_nonneg_left (by positivity : 0 ≤ 1 / (2 : ℝ)^h))
  apply le_of_mul_le_mul_right _ hr
  calc
    r * r = ∑ i, q i := Real.mul_self_sqrt (sum_nonneg fun i _ => hq i)
    _ ≤ ∑ i, c i * r := sum_le_sum fun i _ => each i
    _ = _ := (sum_mul _ _ _).symm

theorem upper {V C : Type} [Fintype V] [Fintype C] [DecidableEq V]
    (S : C → Finset V) (p : C → ℝ) (hp : ∀ i, 0 ≤ p i) (hs : ∑ i, p i = 1)
    (hc : ∀ i, p i * 2 ^ (S i).card ≤ 1) (h : ℕ) (hn : Fintype.card V ≤ 2^h) :
    1 + (∑ v : V, Real.sqrt (∑ i : C, if v ∈ S i then p i else 0)) ≤
      (2*(h:ℝ)+4) * (∑ i, Real.sqrt (p i)) := by
  have mass : 1 ≤ ∑ i, Real.sqrt (p i) := by
    rw [← hs]
    apply sum_le_sum
    intro i hi
    have hi1 : p i ≤ 1 := (single_le_sum (f := p) (fun j _ => hp j) hi).trans hs.le
    exact Real.le_sqrt_of_sq_le (by nlinarith [hp i])
  have flat : (∑ _v : V, 1 / (2 : ℝ)^h) ≤ 1 := by
    rw [sum_const, card_univ, nsmul_eq_mul, ← mul_div_assoc, mul_one]
    apply (div_le_iff₀ (by positivity : (0:ℝ) < 2^h)).mpr
    rw [one_mul]
    exact_mod_cast hn
  have col (i : C) :
      (∑ v : V, if v ∈ S i then charge h (S i).card (p i) else 0) ≤
        (2*(h:ℝ)+2) * Real.sqrt (p i) := by
    rw [sum_ite_mem, univ_inter, sum_const, nsmul_eq_mul]
    exact total_charge (hp i) (hc i) ((card_le_univ _).trans hn)
  have rows := sum_le_sum (s := univ) (fun v _ => row_bound S p hp h v)
  rw [sum_add_distrib, sum_comm (s := univ) (t := univ)] at rows
  have cols := sum_le_sum (s := univ) (fun i _ => col i)
  rw [← mul_sum] at cols
  linarith

end Fair
