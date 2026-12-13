module

public import Solution

@[expose] public section

/-! A soft filter on projection sizes. It passes almost the whole uniform
collision lower bound but exponentially attenuates pairs outside the middle. -/
set_option autoImplicit false
namespace Contact399
open Finset
open scoped Classical

def rho : ℚ := 99999/100000
def leftScale : ℚ := 99512/100000
def rightScale : ℚ := 100512/100000
def leftTilt : ℚ := 51/50
def rightTilt : ℚ := 49/50

def window (n k : ℕ) : ℚ :=
  min 1 (min (leftScale^n * leftTilt^k) (rightScale^n * rightTilt^k))

theorem window_nonneg (n k : ℕ) : 0 ≤ window n k := by
  unfold window leftScale rightScale leftTilt rightTilt
  exact le_min zero_le_one (le_min
    (mul_nonneg (pow_nonneg (by norm_num) _) (pow_nonneg (by norm_num) _))
    (mul_nonneg (pow_nonneg (by norm_num) _) (pow_nonneg (by norm_num) _)))

theorem window_price (n k : ℕ) :
    (1/3:ℚ)^k ≤ window n k * (1/3:ℚ)^k +
      (1/leftScale)^n * (1/(3*leftTilt))^k +
      (1/rightScale)^n * (1/(3*rightTilt))^k := by
  have aux (s t : ℚ) (hs : 0 < s) (ht : 0 < t) (h : s^n * t^k ≤ 1) :
      (1/3:ℚ)^k ≤ (1/s)^n * (1/(3*t))^k := by
    have pos := mul_pos (pow_pos hs n) (pow_pos ht k)
    apply (mul_le_mul_iff_left₀ pos).mp
    rw [mul_mul_mul_comm,← mul_pow,← mul_pow,one_div_mul_cancel hs.ne',one_pow,one_mul]
    have e : 1/(3*t)*t = (1:ℚ)/3 := by
      rw [div_mul_eq_div_div,div_mul_cancel₀ _ ht.ne']
    rw [e]
    exact mul_le_of_le_one_right (pow_nonneg (by norm_num) _) h
  have l : 0 < leftScale := by unfold leftScale; norm_num
  have r : 0 < rightScale := by unfold rightScale; norm_num
  have u : 0 < leftTilt := by unfold leftTilt; norm_num
  have v : 0 < rightTilt := by unfold rightTilt; norm_num
  have x := mul_nonneg (window_nonneg n k) (pow_nonneg (by norm_num : (0:ℚ) ≤ 1/3) k)
  have y := mul_pos (pow_pos (one_div_pos.mpr l) n) (pow_pos (one_div_pos.mpr (mul_pos (by norm_num : (0:ℚ) < 3) u)) k)
  have z := mul_pos (pow_pos (one_div_pos.mpr r) n) (pow_pos (one_div_pos.mpr (mul_pos (by norm_num : (0:ℚ) < 3) v)) k)
  by_cases a : leftScale^n * leftTilt^k ≤ 1
  · linarith [aux _ _ l u a]
  by_cases b : rightScale^n * rightTilt^k ≤ 1
  · linarith [aux _ _ r v b]
  have e : window n k = 1 := min_eq_left (le_min (le_of_not_ge a) (le_of_not_ge b))
  rw [e]
  linarith

theorem retained (n : ℕ) :
    (1 - 2 * rho^n) * (4/3:ℚ)^n ≤
      ∑ I : Finset (Fin n), window n I.card * (1/3:ℚ)^I.card := by
  have f (z : ℚ) : (∑ I : Finset (Fin n), z^I.card) = (1 + z)^n := by
    simpa using series (univ : Finset (Fin n)) z
  have h := sum_le_sum (s := univ) (fun I : Finset (Fin n) => fun _ => window_price n I.card)
  rw [sum_add_distrib,sum_add_distrib,← mul_sum,← mul_sum,f,f,f,← mul_pow,← mul_pow] at h
  have l := pow_le_pow_left₀
    (by unfold leftScale leftTilt; norm_num : 0 ≤ 1/leftScale*(1+1/(3*leftTilt)))
    (by unfold leftScale leftTilt rho; norm_num : 1/leftScale*(1+1/(3*leftTilt)) ≤ rho*(4/3)) n
  have r := pow_le_pow_left₀
    (by unfold rightScale rightTilt; norm_num : 0 ≤ 1/rightScale*(1+1/(3*rightTilt)))
    (by unfold rightScale rightTilt rho; norm_num : 1/rightScale*(1+1/(3*rightTilt)) ≤ rho*(4/3)) n
  rw [show (1:ℚ)+1/3=4/3 by norm_num] at h
  rw [mul_pow rho] at l r
  linarith only [h,l,r]

def Middle (n a : ℕ) : Prop := 49*n < 100*a ∧ 100*a < 51*n

theorem tails (n a : ℕ) (h : ¬ Middle n a) :
    leftScale^n * (1 + leftTilt)^a ≤ rho^n * 2^a ∨
    rightScale^n * (1 + rightTilt)^a ≤ rho^n * 2^a := by
  have aux (s t : ℚ) (d : ℕ) (hs : 0 ≤ s) (ht : 0 ≤ t)
      (he : s^100 * t^d ≤ rho^100) (hp : t^(100*a) ≤ t^(d*n)) :
      s^n * (t*2)^a ≤ rho^n * 2^a := by
    rw [mul_pow,← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ (pow_nonneg (by norm_num) _)
    have hr : 0 ≤ rho := by unfold rho; norm_num
    apply le_of_pow_le_pow_left₀ (by decide : (100:ℕ) ≠ 0) (pow_nonneg hr n)
    rw [mul_pow,← pow_mul,← pow_mul,← pow_mul,mul_comm n 100,mul_comm a 100]
    have x := pow_le_pow_left₀ (mul_nonneg (pow_nonneg hs _) (pow_nonneg ht _)) he n
    rw [mul_pow,← pow_mul,← pow_mul,← pow_mul] at x
    exact (mul_le_mul_of_nonneg_left hp (pow_nonneg hs _)).trans x
  unfold Middle at h
  by_cases e : 100*a ≤ 49*n
  · left
    rw [show 1+leftTilt = (101/100:ℚ)*2 by unfold leftTilt; norm_num]
    exact aux _ _ 49 (by unfold leftScale; norm_num) (by norm_num)
      (by unfold leftScale rho; decide +kernel) (pow_le_pow_right₀ (by norm_num) e)
  · right
    rw [show 1+rightTilt = (99/100:ℚ)*2 by unfold rightTilt; norm_num]
    exact aux _ _ 51 (by unfold rightScale; norm_num) (by norm_num)
      (by unfold rightScale rho; decide +kernel)
      (pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega))

variable {n : ℕ}
theorem window_sum (E : Finset (Fin n)) :
    (∑ I ∈ E.powerset, window n I.card) ≤
      (if Middle n E.card then (2:ℚ)^E.card else 0) + rho^n * 2^E.card := by
  have aux (s t : ℚ) (h : ∀ k, window n k ≤ s^n * t^k) :
      (∑ I ∈ E.powerset, window n I.card) ≤ s^n * (1+t)^E.card := by
    rw [← series, mul_sum]
    exact sum_le_sum fun I _ => h I.card
  split
  next hm =>
    have hh : (∑ I ∈ E.powerset, window n I.card) ≤ ∑ _I ∈ E.powerset, (1:ℚ) :=
      sum_le_sum fun _ _ => min_le_left _ _
    simp only [sum_const,card_powerset,nsmul_eq_mul,Nat.cast_pow,Nat.cast_ofNat,mul_one] at hh
    exact hh.trans (le_add_of_nonneg_right (mul_nonneg
      (pow_nonneg (by unfold rho; norm_num) _) (pow_nonneg (by norm_num) _)))
  next hm =>
    rw [zero_add]
    rcases tails n E.card hm with e|e
    · exact (aux leftScale leftTilt (fun _ => (min_le_right _ _).trans (min_le_left _ _))).trans e
    · exact (aux rightScale rightTilt (fun _ => (min_le_right _ _).trans (min_le_right _ _))).trans e

end Contact399
