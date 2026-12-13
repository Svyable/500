module

public import Tilt

@[expose] public section

/-! A fixed old mask cannot meet many of the new mask incidences even
when the starting vertex is prescribed adversarially. -/
set_option autoImplicit false
namespace Contact399
open Finset
open scoped Classical
variable {n : ℕ} {C Q : Finset (W n)} {x y q r : W n}

namespace MaskTail

def tilt (a b c : Fin 3) : ℚ :=
  if a = b then base a c
  else if a = c then 40/41 else if b = c then 18/41 else 24/41

def localSum (a b c : Fin 3) : ℚ :=
  ∑ t : Fin 3, if (t = a ↔ t = c) then
    (if a = c then 2/3 else 1) * (if b = t then 4/3 else 1) else 0

theorem table : ∀ a b, (∑ c, tilt a b c = 2) ∧
    ∀ c, (0 ≤ tilt a b c ∧ tilt a b c ≤ 1) ∧
      0 ≤ localSum a b c ∧ localSum a b c ≤ 41/18 * tilt a b c := by
  decide +kernel

def mgf (r q : W n) : ℚ := (4/3:ℚ)^(agreements r q).card

theorem split_sum (x r y : W n) :
    (∑ q ∈ partners x y, (2/3:ℚ)^(agreements x y).card * mgf r q) =
    ∏ i, localSum (x i) (r i) (y i) := by
  unfold localSum
  rw [Fintype.prod_sum,partners,sum_filter]
  refine sum_congr rfl fun q _ => ?_
  simp only [prod_ite_zero,mem_univ,forall_const,prod_mul_distrib,← prod_filter,
    prod_const, mgf, agreements]
  by_cases h : hits q x = hits q y
  · rw [ite_eq_left h,ite_eq_left (compatible.mp (mem_filter.mpr ⟨mem_univ _,h⟩))]
  · rw [ite_eq_right h]
    split
    next he => exact False.elim (h (mem_filter.mp (compatible.mpr he)).2)
    · rfl

theorem moment (h : Trifferent C) (x r : W n) :
    (∑ y ∈ C, ∑ q ∈ partners x y, (2/3:ℚ)^(agreements x y).card * mgf r q) ≤
      2 * (41/18:ℚ)^n := by
  simp_rw [split_sum]
  have cap := tilted_box h (fun i => tilt (x i) (r i))
    (fun i a => ((table (x i) (r i)).2 a).1) (fun i => (table (x i) (r i)).1)
  rw [mul_comm]
  apply le_trans _ (mul_le_mul_of_nonneg_left cap (by norm_num : (0:ℚ) ≤ (41/18)^n))
  rw [mul_sum]
  apply sum_le_sum
  intro y _
  have b := prod_le_prod₀ (s := (univ : Finset (Fin n)))
    (fun i _ => ((table (x i) (r i)).2 (y i)).2.1)
    (fun i _ => ((table (x i) (r i)).2 (y i)).2.2)
  simpa only [prod_mul_distrib,prod_const,card_univ,Fintype.card_fin] using b

def Crowded (r q : W n) : Prop := 49*n ≤ 100*(agreements r q).card

theorem incompatible (small : ¬Crowded r q) (m : Middle n (agreements x y).card)
    (hq : q ∈ partners x y) (hr : r ∈ partners x y) : False := by
  have sub : (agreements x y)ᶜ ⊆ agreements r q := by
    intro i hi
    have ne : x i ≠ y i := by simpa [agreements] using hi
    have := compatible.mp hq i
    have := compatible.mp hr i
    exact mem_filter.mpr ⟨mem_univ _,by omega⟩
  have sz := card_le_card sub
  rw [card_compl,Fintype.card_fin] at sz
  unfold Crowded at small
  unfold Middle at m
  omega

def stretch : ℚ := 10109/10000

theorem tail_price (h : Crowded r q) :
    (stretch * (41/36))^n ≤ mgf r q := by
  have cert : (stretch * (41/36))^100 ≤ (4/3:ℚ)^49 := by unfold stretch; decide +kernel
  apply le_of_pow_le_pow_left₀ (by decide : (100:ℕ) ≠ 0) (by unfold mgf; exact pow_nonneg (by norm_num) _)
  unfold mgf
  rw [← pow_mul,← pow_mul,mul_comm n 100,pow_mul]
  apply (pow_le_pow_left₀ (by unfold stretch; norm_num) cert n).trans
  rw [← pow_mul,mul_comm _ 100]
  exact pow_le_pow_right₀ (by norm_num) h

noncomputable def badWeight (x y r : W n) : ℚ :=
  ∑ q ∈ partners x y, if Crowded r q then share x y else 0

theorem bad_nonneg (x y r : W n) : 0 ≤ badWeight x y r :=
  sum_nonneg fun _ _ => by split <;> [exact share_nonneg _ _; exact le_rfl]

theorem tail (h : Trifferent C) (x r : W n) :
    stretch^n * (∑ y ∈ C, badWeight x y r) ≤ 2 * 2^n := by
  apply (mul_le_mul_iff_left₀ (pow_pos (by norm_num : (0:ℚ) < 41/36) n)).mp
  rw [mul_right_comm, mul_assoc (2:ℚ),← mul_pow 2,show (2:ℚ)*(41/36)=41/18 by norm_num]
  apply le_trans _ (moment h x r)
  rw [← mul_pow,mul_sum]
  apply sum_le_sum
  intro y _
  rw [badWeight,mul_sum]
  apply sum_le_sum
  intro q _
  have u : 0 ≤ mgf r q := pow_nonneg (by norm_num) _
  have v : 0 ≤ (2/3:ℚ)^(agreements x y).card := pow_nonneg (by norm_num) _
  split
  next e =>
    rw [mul_comm]
    unfold share
    split
    · exact mul_le_mul_of_nonneg_left (tail_price e) v
    · rw [zero_mul]; exact mul_nonneg v u
  · rw [mul_zero]; exact mul_nonneg v u

end MaskTail
end Contact399
