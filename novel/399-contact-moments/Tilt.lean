module

public import Cycles
public import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset

@[expose] public section

/-! A product of arbitrary fractional binary boxes.  Each coordinate
is allowed its own probability law on the excluded letter. -/
set_option autoImplicit false
namespace Contact399
open Finset
open scoped Classical
variable {n : ℕ} {C : Finset (W n)} {x y z q : W n}

/-- The weights are the probabilities of *keeping* each of three letters.
They need not be the same at different positions. -/
theorem tilted_box (hc : Trifferent C) (w : Fin n → Fin 3 → ℚ)
    (rangeW : ∀ i a, 0 ≤ w i a ∧ w i a ≤ 1)
    (total : ∀ i, ∑ a, w i a = 2) :
    (∑ z ∈ C, ∏ i, w i (z i)) ≤ 2 := by
  let p := fun i a => 1 - w i a
  have sumP (i : Fin n) : ∑ a, p i a = 1 := by
    norm_num [p,sum_sub_distrib,total]
  have one : (∑ q : W n, ∏ i, p i (q i)) = 1 := by
    rw [← Fintype.prod_sum]
    simp [sumP]
  have keep (i : Fin n) (a : Fin 3) :
      (∑ b, if a ≠ b then p i b else 0) = w i a := by
    have e := sumP i
    rw [← add_sum_erase _ _ (mem_univ a)] at e
    rw [← add_sum_erase _ _ (mem_univ a),ite_eq_right (by simp),zero_add]
    rw [sum_congr rfl (g := p i) (fun b mb => ite_eq_left (mem_erase.mp mb).1.symm)]
    unfold p at *
    linarith
  have calcW (z : W n) :
      (∏ i, w i (z i)) = ∑ q : W n, if Avoids q z then ∏ i, p i (q i) else 0 := by
    have h := Fintype.prod_sum (fun i (a : Fin 3) => if z i ≠ a then p i a else 0)
    simp only [keep,prod_ite_zero,mem_univ,forall_const] at h
    rw [h]
    refine sum_congr rfl fun q _ => ?_
    by_cases e : Avoids q z
    · rw [ite_eq_left e]; unfold Avoids at e; rw [ite_eq_left e]
    · rw [ite_eq_right e]; unfold Avoids at e; rw [ite_eq_right e]
  simp_rw [calcW]
  rw [sum_comm]
  calc
    _ ≤ ∑ q : W n, 2 * ∏ i, p i (q i) := by
      apply sum_le_sum
      intro q _
      rw [← sum_filter,sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast box_size hc q)
        (prod_nonneg fun i _ => sub_nonneg.mpr (rangeW i (q i)).2)
    _ = 2 := by rw [← mul_sum,one,mul_one]

def base (a b : Fin 3) : ℚ := if a = b then 1 else 1/2
def weightXZ (x z : W n) : ℚ := ∏ i, base (x i) (z i)

theorem weightXZ_eq (x z : W n) : weightXZ x z * 2^n = (2:ℚ)^(agreements x z).card := by
  have t : (2:ℚ)^n = ∏ _i : Fin n, (2:ℚ) := by simp
  rw [weightXZ,t,← prod_mul_distrib]
  have e : ∀ a b, base a b * 2 = (if a = b then 2 else (1:ℚ)) := by decide +kernel
  simp only [e,← prod_filter,prod_const,agreements]

theorem weightXZ_pos (x z : W n) : 0 < weightXZ x z :=
  prod_pos fun _ _ => by unfold base; split <;> norm_num

theorem weightXZ_cap (h : Trifferent C) (x : W n) : ∑ z ∈ C, weightXZ x z ≤ 2 := by
  apply tilted_box h (fun i => base (x i))
  · exact fun i => (show ∀ a b, 0 ≤ base a b ∧ base a b ≤ 1 by decide +kernel) (x i)
  · exact fun i => (show ∀ a, ∑ b, base a b = 2 by decide +kernel) (x i)

end Contact399
