module

public import MaskTail

@[expose] public section

/-! Escape from all middle shells around a prescribed list of rivals.
The two centers can be arbitrary ternary words. -/
set_option autoImplicit false
namespace Contact399
open Finset
open ProofAtlas500.Trifference (supp)
open scoped Classical
variable {n : ℕ} {C : Finset (W n)} {x y u : W n}

theorem complementary (x u : W n) :
    (supp x u).card + (agreements x u).card = n := by
  have e : supp x u = (agreements x u)ᶜ := by ext; simp [supp,agreements]
  rw [e,card_compl,Fintype.card_fin,Nat.sub_add_cancel (by simpa using (agreements x u).card_le_univ)]

namespace Rival

def tilt (a b c : Fin 3) : ℚ :=
  if a = b then base a c else if c = a then 883/1000 else if c = b then 602/1000 else 515/1000

theorem table : ∀ a b, (∑ c, tilt a b c = 2) ∧ ∀ c,
    (0 ≤ tilt a b c ∧ tilt a b c ≤ 1) ∧
    base a c * (if a ≠ b then 103/100 else 1) * (if b = c then 7/6 else 1)
      ≤ tilt a b c * (if a = c then 7/6 else 1) := by decide +kernel

def kernel (x u y : W n) := ∏ i, tilt (x i) (u i) (y i)

theorem move (x u y : W n) :
    weightXZ x y * (103/100:ℚ)^(supp x u).card * (7/6:ℚ)^(agreements u y).card ≤
      kernel x u y * (7/6:ℚ)^(agreements x y).card := by
  have h := prod_le_prod₀ (s := (univ : Finset (Fin n)))
    (fun i _ => mul_nonneg (mul_nonneg
      (show 0 ≤ base (x i) (y i) from by unfold base; split <;> norm_num)
      (by split <;> norm_num)) (by split <;> norm_num))
    (fun i _ => ((table (x i) (u i)).2 (y i)).2)
  simpa only [prod_mul_distrib,← prod_filter,prod_const,supp,agreements,kernel,weightXZ] using h

def Close (x u y : W n) : Prop :=
  7 * (agreements x y).card ≤ 7 * (agreements u y).card + (supp x u).card

theorem escape (f : 7*n/50 < (supp x u).card)
    (mid : Middle n (agreements x y).card) (free : ¬Close x u y) :
    100 * (agreements u y).card < 49*n := by
  unfold Close at free
  unfold Middle at mid
  omega

def stretch : ℚ := 1001/1000

theorem tariff {a b d : ℕ} (f : 7*n/50 < d) (e : 7*a ≤ 7*b + d) :
    stretch^n * (7/6:ℚ)^a ≤ (103/100:ℚ)^d * (7/6:ℚ)^b := by
  have p : (7/6:ℚ) * stretch^50 ≤ (103/100:ℚ)^7 := by unfold stretch; decide +kernel
  have q : (7/6:ℚ)^(7*a) ≤ (7/6:ℚ)^(7*b) * (7/6:ℚ)^d := by
    rw [← pow_add]; exact pow_le_pow_right₀ (by norm_num) e
  have r : stretch^(7*n) ≤ stretch^(50*d) :=
    pow_le_pow_right₀ (by unfold stretch; norm_num) (by omega)
  have t : (7/6:ℚ)^d * stretch^(50*d) ≤ (103/100:ℚ)^(7*d) := by
    rw [pow_mul,pow_mul,← mul_pow]
    exact pow_le_pow_left₀ (by unfold stretch; norm_num) p d
  apply le_of_pow_le_pow_left₀ (by decide : (7:ℕ) ≠ 0)
    (mul_nonneg (pow_nonneg (by norm_num) _) (pow_nonneg (by norm_num) _))
  rw [mul_pow,mul_pow,← pow_mul,← pow_mul,← pow_mul,← pow_mul,
    mul_comm n 7,mul_comm a 7,mul_comm b 7,mul_comm d 7]
  apply (mul_le_mul r q (pow_nonneg (by norm_num) _) (pow_nonneg (by unfold stretch; norm_num) _)).trans
  rw [mul_comm _ ((7/6:ℚ)^d),← mul_assoc,mul_comm (stretch^_)]
  exact mul_le_mul_of_nonneg_right t (pow_nonneg (by norm_num) _)

theorem tail (h : Trifferent C) (f : 7*n/50 < (supp x u).card) :
    stretch^n * (∑ y ∈ C, if Close x u y then edge x y else 0) ≤ 2 * 2^n := by
  have cap : (∑ y ∈ C, kernel x u y) ≤ 2 :=
    tilted_box h (fun i => tilt (x i) (u i)) (fun i a => ((table (x i) (u i)).2 a).1)
      (fun i => (table (x i) (u i)).1)
  apply le_trans _ (mul_le_mul_of_nonneg_right cap (pow_nonneg (by norm_num) n))
  rw [mul_sum,sum_mul]
  apply sum_le_sum
  intro y _
  have k : 0 ≤ kernel x u y := prod_nonneg fun i _ => ((table (x i) (u i)).2 (y i)).1.1
  have z := mul_nonneg k (pow_nonneg (by norm_num : (0:ℚ) ≤ 2) n)
  split
  next e =>
    unfold edge
    split
    · rw [← weightXZ_eq,← mul_assoc,mul_comm (stretch^n)]
      apply mul_le_mul_of_nonneg_right _ (pow_nonneg (by norm_num) _)
      apply (mul_le_mul_iff_left₀ (pow_pos (by norm_num : (0:ℚ) < 7/6)
        (agreements x y).card)).mp
      rw [mul_assoc]
      apply (mul_le_mul_of_nonneg_left (tariff f e) (weightXZ_pos x y).le).trans
      rw [← mul_assoc]
      exact move x u y
    · rwa [mul_zero]
  · rwa [mul_zero]

end Rival
end Contact399
