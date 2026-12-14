module

public import SizeMoment
public import MiddleSum
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

@[expose] public section

/-! The projection quadratic is applied to literal ordered-pair counts
of an arbitrary trifferent code. No collision table is assumed. -/
set_option autoImplicit false

namespace Contact399
open Finset
open scoped Classical
variable {n : ℕ} {C : Finset (W n)}

noncomputable def collNat (C : Finset (W n)) (I : Finset (Fin n)) : ℕ :=
  ∑ x ∈ C, ∑ y ∈ C, if x ≠ y ∧ Agree I x y then 1 else 0

theorem collNat_cast (C : Finset (W n)) (I : Finset (Fin n)) :
    (collNat C I : ℚ) = coll C I := by
  unfold collNat coll
  rw [Nat.cast_sum]
  apply sum_congr rfl
  intro x _
  rw [Nat.cast_sum]
  apply sum_congr rfl
  intro y _
  split <;> norm_num

/-- The diagonal never contributes to a collision count. -/
theorem coll_sharp_range (C : Finset (W n)) (I : Finset (Fin n)) :
    coll C I ≤ (C.card : ℚ)^2 - C.card := by
  calc
    coll C I ≤ ∑ x ∈ C, ∑ y ∈ C, if x ≠ y ∧ True ∧ True then (1:ℚ) else 0 := by
      unfold coll
      apply sum_le_sum
      intro x _
      apply sum_le_sum
      intro y _
      by_cases h : x = y <;> by_cases a : Agree I x y <;> simp [h,a]
    _ = _ := by simpa using offdiag C (fun _ => True)

noncomputable def groupedColl (C : Finset (W n)) (j : ℕ) : ℤ :=
  ∑ I ∈ (univ : Finset (Fin n)).powersetCard j, (collNat C I : ℤ)

theorem groupedColl_cast (C : Finset (W n)) (j : ℕ) :
    (groupedColl C j : ℚ) =
      ∑ I ∈ (univ : Finset (Fin n)).powersetCard j, coll C I := by
  simp only [groupedColl,Int.cast_sum,Int.cast_natCast,collNat_cast]

theorem groupedColl_upper (C : Finset (W n)) (j : ℕ) :
    groupedColl C j ≤ (n.choose j : ℤ)*((C.card : ℤ)^2-C.card) := by
  have q : (groupedColl C j : ℚ) ≤
      (n.choose j : ℚ)*((C.card : ℚ)^2-C.card) := by
    rw [groupedColl_cast]
    calc
      _ ≤ ∑ _I ∈ (univ : Finset (Fin n)).powersetCard j,
          ((C.card : ℚ)^2-C.card) :=
        sum_le_sum fun I _ => coll_sharp_range C I
      _ = _ := by simp [sum_const,nsmul_eq_mul,card_powersetCard]
  exact_mod_cast q

theorem groupedColl_lower (C : Finset (W n)) (j : ℕ) :
    (3:ℤ)^j*groupedColl C j ≥ (n.choose j : ℤ)*((C.card : ℤ)^2-3^j*C.card) := by
  have unit : (3:ℚ)^j*(1/3:ℚ)^j = 1 := by rw [← mul_pow]; norm_num
  have per (I : Finset (Fin n))
      (hI : I ∈ (univ : Finset (Fin n)).powersetCard j) :
      (C.card : ℚ)^2-3^j*C.card ≤ 3^j*coll C I := by
    have p := projection C I
    rw [(mem_powersetCard.mp hI).2] at p
    have e := mul_le_mul_of_nonneg_left p (pow_nonneg (by norm_num : (0:ℚ) ≤ 3) j)
    have eq : (3:ℚ)^j*((C.card : ℚ)^2*(1/3:ℚ)^j) = (C.card : ℚ)^2 := by
      calc
        _ = (C.card : ℚ)^2*((3:ℚ)^j*(1/3:ℚ)^j) := by ring
        _ = _ := by rw [unit,mul_one]
    rw [eq] at e
    linarith only [e]
  have q : (n.choose j : ℚ)*((C.card : ℚ)^2-3^j*C.card) ≤
      (3:ℚ)^j*(groupedColl C j : ℚ) := by
    rw [groupedColl_cast,mul_sum]
    calc
      _ = ∑ _I ∈ (univ : Finset (Fin n)).powersetCard j,
          ((C.card : ℚ)^2-3^j*C.card) := by simp [sum_const,nsmul_eq_mul,card_powersetCard]
      _ ≤ _ := sum_le_sum per
  exact_mod_cast q

/-- Group a signed projection moment by literal subset cardinality. -/
theorem groupedColl_moment (C : Finset (W n)) (k : ℕ) :
    (∑ j ∈ range (k+1), ((j:ℚ)-4)*(groupedColl C j : ℚ)) =
      ∑ I ∈ (univ : Finset (Finset (Fin n))).filter (fun I => I.card ≤ k),
        ((I.card : ℚ)-4)*coll C I := by
  let T := (univ : Finset (Finset (Fin n))).filter (fun I => I.card ≤ k)
  have fibers (j : ℕ) (hj : j ∈ range (k+1)) :
      T.filter (fun I => I.card = j) = (univ : Finset (Fin n)).powersetCard j := by
    have hj' : j ≤ k := by have := mem_range.mp hj; omega
    ext I
    simp only [T,mem_filter,mem_univ,true_and,mem_powersetCard,subset_univ]
    constructor
    · exact fun h => h.2
    · intro h
      exact ⟨h ▸ hj',h⟩
  calc
    _ = ∑ j ∈ range (k+1), ∑ I ∈ T.filter (fun I => I.card = j),
        ((I.card : ℚ)-4)*coll C I := by
      apply sum_congr rfl
      intro j hj
      rw [groupedColl_cast,mul_sum]
      apply sum_congr (fibers j hj).symm
      intro I hI
      rw [(mem_powersetCard.mp hI).2]
    _ = _ := Finset.sum_fiberwise_of_maps_to
      (fun I hI => mem_range.mpr (Nat.lt_succ_of_le (mem_filter.mp hI).2)) _

theorem list_range_sum_int (k : ℕ) (f : ℕ → ℤ) :
    ((List.range k).map f).sum = ∑ j ∈ range k, f j := by
  induction k with
  | zero => simp
  | succ k ih => rw [List.range_succ,List.map_append,List.sum_append,sum_range_succ,ih]; simp

/-- The discarded tail has nonnegative coefficients; the actual code
supplies the truncated integer moment used by the finite arithmetic. -/
theorem groupedColl_truncated (h : Trifferent C) (k : ℕ) (hk : 4 ≤ k) :
    ((List.range (k+1)).map (fun j : ℕ => ((j:ℤ)-4)*groupedColl C j)).sum ≤
      8*3^n-8*(C.card : ℤ)*2^n := by
  let T := (univ : Finset (Finset (Fin n))).filter (fun I => I.card ≤ k)
  have tail : (∑ I ∈ T, ((I.card : ℚ)-4)*coll C I) ≤
      ∑ I : Finset (Fin n), ((I.card : ℚ)-4)*coll C I := by
    apply sum_le_sum_of_subset_of_nonneg (subset_univ T)
    intro I _ hI
    have hb : 4 ≤ I.card := by
      have hnot : ¬ I.card ≤ k := by simpa [T] using hI
      omega
    exact mul_nonneg (sub_nonneg.mpr (by exact_mod_cast hb)) (coll_range C I).1
  have q : (∑ j ∈ range (k+1), ((j:ℚ)-4)*(groupedColl C j : ℚ)) ≤
      8*3^n-8*(C.card : ℚ)*2^n := by
    rw [groupedColl_moment]
    exact tail.trans (by linarith only [signed_moment h,
      show 0 ≤ (deviation C : ℚ) by exact_mod_cast deviation_nonneg C])
  rw [list_range_sum_int]
  exact_mod_cast q

theorem density_cap_int (h : Trifferent C) :
    (C.card : ℤ)*2^n ≤ 2*3^n := by
  have cap := (density_bounds h).2
  have q := mul_le_mul_of_nonneg_right cap (pow_nonneg (by norm_num : (0:ℚ) ≤ 3) n)
  unfold density at q
  rw [mul_assoc,← mul_pow,show (2/3:ℚ)*3=2 by norm_num] at q
  exact_mod_cast q

/-- Actual ternary-code theorem through the previously missing middle window. -/
theorem strict_middle_code (h : Trifferent C) (hn : 25 ≤ n) (hn' : n ≤ 38) :
    (n:ℚ)*density C^2 < 32 := by
  have hcut : 4 ≤ ProjectionBridge.cutoff n := by unfold ProjectionBridge.cutoff; omega
  have q := ProjectionBridge.projection_middle n (C.card : ℤ) (groupedColl C)
    hn hn' (Int.natCast_nonneg _) (density_cap_int h)
    (fun j _ _ => groupedColl_upper C j)
    (fun j _ _ => groupedColl_lower C j)
    (groupedColl_truncated h (ProjectionBridge.cutoff n) hcut)
  have qr : (n:ℚ)*4^n*(C.card : ℚ)^2 < 32*9^n := by exact_mod_cast q
  have eq : ((n:ℚ)*density C^2)*9^n = (n:ℚ)*4^n*(C.card : ℚ)^2 := by
    unfold density
    rw [mul_pow,← pow_mul,Nat.mul_comm n 2,pow_mul]
    calc
      _ = (n:ℚ)*(C.card : ℚ)^2*(((2/3:ℚ)^2)^n*9^n) := by ring
      _ = _ := by rw [← mul_pow]; norm_num; ring
  apply (mul_lt_mul_iff_right₀ (pow_pos (by norm_num : (0:ℚ) < 9) n)).mp
  rw [eq]
  exact qr

theorem strict_25 (h : Trifferent C) (hn : 25 ≤ n) : (n:ℚ)*density C^2 < 32 := by
  by_cases hm : n ≤ 38
  · exact strict_middle_code h hn hm
  · exact strict_size h (by omega)

end Contact399

namespace Trifference
theorem four_sqrt_two_25 (n : ℕ) (hn : 25 ≤ n) (C : Finset (Fin n → Fin 3))
    (h : ∀ x ∈ C, ∀ y ∈ C, ∀ z ∈ C, x ≠ y → x ≠ z → y ≠ z →
      ∃ i, x i ≠ y i ∧ x i ≠ z i ∧ y i ≠ z i) :
    Real.sqrt n * (C.card * (2/3:ℝ)^n) < 4 * Real.sqrt 2 := by
  have q := Contact399.strict_25 (C := C) h hn
  unfold Contact399.density at q
  have qr := (Rat.cast_lt (K := ℝ)).mpr q
  push_cast at qr
  by_contra! bad
  have b := pow_le_pow_left₀ (mul_nonneg (by norm_num : (0:ℝ) ≤ 4) (Real.sqrt_nonneg _)) bad 2
  rw [mul_pow,mul_pow,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2),
    Real.sq_sqrt (Nat.cast_nonneg n)] at b
  linarith only [b,qr]
end Trifference
