module

public import Mathlib.Algebra.Order.Field.Rat
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section
namespace Contact399

def errA (n : ℕ) : ℚ := 2*n*(28/29:ℚ)^n + 256*(15/16:ℚ)^n
def errB (n : ℕ) : ℚ := 2*n*(29/30:ℚ)^n
def scale (n : ℕ) : ℚ := n*((n:ℚ)-16)

set_option maxRecDepth 4096
set_option maxHeartbeats 1500000

theorem geometric_cost (n : ℕ) (hn : 534 ≤ n) :
    scale n * errA n ≤ 215/100 * (35/36:ℚ)^(n-534) ∧
    scale n * errB n ≤ 4058/1000 * (35/36:ℚ)^(n-534) := by
  induction n, hn using Nat.le_induction with
  | base => decide +kernel
  | succ n hn ih =>
    have big : (534:ℚ) ≤ n := by exact_mod_cast hn
    have step (r : ℚ) (hr : 0 ≤ r) (hu : r ≤ 29/30) :
        scale (n+1) * ((n:ℚ)+1) * r^(n+1) ≤
          35/36 * (scale n * n * r^n) ∧
        scale (n+1) * r^(n+1) ≤ 35/36 * (scale n * r^n) := by
      have a : (n:ℚ)+1 ≤ 535/534*n := by linarith
      have b : (n:ℚ)+1-16 ≤ 519/518*(n-16) := by linarith
      have c : scale (n+1) ≤ (535/534)*(519/518)*scale n := by
        unfold scale
        push_cast
        linarith only [mul_le_mul a b (by linarith) (by linarith)]
      have p : 0 ≤ scale (n+1) := by
        unfold scale
        push_cast
        exact mul_nonneg (by linarith) (by linarith)
      have d := mul_le_mul c a (by linarith) (p.trans c)
      rw [pow_succ]
      constructor
      · have e := mul_le_mul_of_nonneg_left hu
          (mul_nonneg p (show 0 ≤ (n:ℚ)+1 by linarith))
        have f : scale (n+1)*((n:ℚ)+1)*r ≤ 35/36*(scale n*n) := by
          linarith only [d,e,mul_nonneg p (show 0 ≤ (n:ℚ)+1 by linarith)]
        linarith only [mul_le_mul_of_nonneg_right f (pow_nonneg hr n)]
      · have f : scale (n+1)*r ≤ 35/36*scale n := by
          linarith only [c,p,mul_le_mul_of_nonneg_left hu p]
        linarith only [mul_le_mul_of_nonneg_right f (pow_nonneg hr n)]
    rw [show n+1-534 = n-534+1 by omega, pow_succ]
    unfold errA errB at *
    push_cast
    constructor
    · linarith only [ih.1,(step (28/29) (by norm_num) (by norm_num)).1,
        (step (15/16) (by norm_num) (by norm_num)).2]
    · linarith only [ih.2,(step (29/30) (by norm_num) le_rfl).1]

/-- The signed moment with zero defect permits a violation at 533. -/
theorem obstruction533 :
    ∃ m : ℚ, 0 ≤ m ∧ m ≤ 2 ∧
      (533-16)*m^2 + 32*m ≤ 32 + errA 533*m^2 + errB 533*m ∧
      1 < 533 * (((533-16)*m+16)^2 - 32*(533-8)) := by
  exact ⟨219757875/1000000000, by decide +kernel⟩

end Contact399

namespace Contact399
set_option maxHeartbeats 1000000

theorem scaled_square (n : ℕ) (hn : 534 ≤ n) (m : ℚ) (hm : 0 ≤ m)
    (h : ((n:ℚ)-16)*m^2 + 32*m ≤ 32 + errA n*m^2 + errB n*m) :
    (n:ℚ) * ((((n:ℚ)-16)*m+16)^2 - 32*((n:ℚ)-8)) <
      (35/36:ℚ)^(n-534) := by
  obtain ⟨ha,hb⟩ := geometric_cost n hn
  have big : (534:ℚ) ≤ n := by exact_mod_cast hn
  have hs : 1000 ≤ scale n := by
    unfold scale
    nlinarith
  have hp := pow_pos (show (0:ℚ) < 35/36 by norm_num) (n-534)
  have hu := pow_le_one₀ (n := n-534) (show (0:ℚ) ≤ 35/36 by norm_num)
    (show (35:ℚ)/36 ≤ 1 by norm_num)
  have a : errA n ≤ 1/100 := by
    by_contra! ht
    linarith only [ha,hu,mul_le_mul_of_nonneg_right hs (show 0 ≤ errA n by linarith),ht]
  have b : errB n ≤ 1/100 := by
    by_contra! ht
    linarith only [hb,hu,mul_le_mul_of_nonneg_right hs (show 0 ≤ errB n by linarith),ht]
  have cap : m ≤ 11/50 := by
    by_contra! ht
    linarith only [h,ht,sq_nonneg (m-11/50),mul_le_mul_of_nonneg_right big (sq_nonneg m),
      mul_le_mul_of_nonneg_right a (sq_nonneg m),mul_le_mul_of_nonneg_right b hm]
  have aux : 215/100*m^2 + 4058/1000*m < 1 := by
    linarith only [cap,mul_le_mul_of_nonneg_right cap hm]
  have s := mul_le_mul_of_nonneg_left h (show 0 ≤ scale n by linarith)
  have t := mul_le_mul_of_nonneg_right ha (sq_nonneg m)
  have u := mul_le_mul_of_nonneg_right hb hm
  unfold scale at s t u
  linarith only [s,t,u,mul_lt_mul_of_pos_right aux hp]

end Contact399
