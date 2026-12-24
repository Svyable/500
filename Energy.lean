module
public import Slice
@[expose] public section
open Finset
namespace Piles.Slice
variable {k : ℕ} {w : Idx k → ℤ} {S B A : ℤ}

/-- The energy and the uncovered area share a single budget. -/
theorem total_budget (hk : 0 < k) (hb : (k:ℤ)^2 ≤ B)
    (ha : 0 ≤ A) (ha' : A ≤ tri k+k) (hs : S = k*B+A)
    (mass : (k:ℤ)*k*B ≤ ∑ i, w i) :
    holes w S + energy w B ≤ B*k*k*((k:ℤ)-1)+3*B*(k:ℤ)^2 := by
  have htri := twice hk
  have ak : A ≤ (k:ℤ)^2 := by nlinarith [show (1:ℤ) ≤ k by omega]
  have bp : 0 ≤ B := (sq_nonneg _).trans hb
  unfold holes energy
  simp_rw [show ∀ a : ℤ, (a-B)^2 = a^2 - 2*B*a + B^2 by intro a; ring,
    sum_add_distrib,sum_sub_distrib,← mul_sum]
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_mul,hs]
  have ub : 2*A ≤ (k:ℤ)*(k-1)+2*k := by linarith
  linarith only [mul_le_mul_of_nonneg_left mass bp,
    mul_le_mul_of_nonneg_left ub (show 0 ≤ (k:ℤ)*B by positivity),
    mul_le_mul (ak.trans hb) ak ha bp]

#print axioms total_budget
end Piles.Slice
