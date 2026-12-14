module

public import Uniform
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise


@[expose] public section

/-! Uniform linear saving in the normalized trifference bound. -/
set_option autoImplicit false
namespace Contact399
open Finset
open scoped Classical
variable {n : ℕ} {C : Finset (W n)}
-- Size aggregation and kernel recurrence adapted from ShortenedMoment.lean at bf75aee.
theorem sum_by_size (n : ℕ) (f : ℕ → ℚ) :
    (∑ I : Finset (Fin n), f I.card) =
      ∑ k ∈ range (n+1), (n.choose k : ℚ) * f k := by
  classical
  have hm (I : Finset (Fin n)) (_ : I ∈ (univ : Finset (Finset (Fin n)))) :
      I.card ∈ range (n+1) := by
    have h : I.card ≤ n := by simpa using I.card_le_univ
    exact mem_range.mpr (by omega)
  rw [← sum_fiberwise_of_maps_to' (g := fun I : Finset (Fin n) => I.card) hm f]
  apply sum_congr rfl
  intro k _
  have eq : ((univ : Finset (Finset (Fin n))).filter fun I => I.card = k) =
      (univ : Finset (Fin n)).powersetCard k := by
    ext I
    simp
  rw [sum_const,nsmul_eq_mul,eq,card_powersetCard,card_univ,Fintype.card_fin]

def fastChoose (n : ℕ) : ℕ → ℕ
  | 0 => 1
  | k+1 => fastChoose n k * (n-k) / (k+1)

theorem fastChoose_eq (n k : ℕ) : fastChoose n k = n.choose k := by
  induction k with
  | zero => simp [fastChoose]
  | succ k ih =>
    rw [fastChoose,ih,← Nat.choose_succ_right_eq]
    simp

def cutoff (n : ℕ) : ℕ := n/3+1

def aTerm (n k : ℕ) : ℚ :=
  if k < 4 then 0 else if k ≤ cutoff n then ((k:ℚ)-4)*(1/3:ℚ)^k else 0

def bTerm (n k : ℕ) : ℚ :=
  if k < 4 then 0 else if k ≤ cutoff n then 4-(k:ℚ) else 0

theorem local_positive (C : Finset (W n)) (I : Finset (Fin n)) :
    aTerm n I.card * (C.card : ℚ)^2 + bTerm n I.card * C.card ≤
      ((I.card : ℚ)-4)*coll C I + coll C I * loss 4 I.card := by
  unfold aTerm bTerm loss
  by_cases h4 : I.card < 4
  · rw [ite_eq_left h4,ite_eq_left h4,Nat.cast_sub h4.le]
    norm_num
    linarith
  rw [ite_eq_right h4,ite_eq_right h4,Nat.sub_eq_zero_of_le (le_of_not_gt h4),Nat.cast_zero,mul_zero,add_zero]
  have hh : (4:ℚ) ≤ I.card := by exact_mod_cast (le_of_not_gt h4 : 4 ≤ I.card)
  have hpos := sub_nonneg.mpr hh
  by_cases hk : I.card ≤ cutoff n
  · rw [ite_eq_left hk,ite_eq_left hk]
    linarith only [mul_le_mul_of_nonneg_left (projection C I) hpos]
  rw [ite_eq_right hk,ite_eq_right hk,zero_mul,zero_mul,zero_add]
  exact mul_nonneg hpos (coll_range C I).1

def accum (f : ℕ → ℚ) : ℕ → ℚ
  | 0 => 0
  | k+1 => accum f k + f k

theorem accum_eq (f : ℕ → ℚ) (k : ℕ) : accum f k = ∑ i ∈ range k, f i := by
  induction k with
  | zero => simp [accum]
  | succ k ih => rw [accum,ih,sum_range_succ]

def qa (n : ℕ) : ℚ := -76 + accum (fun k => (fastChoose n k : ℚ)*aTerm n k) (n+1)
def qb (n : ℕ) : ℚ := (31/4)*2^n + accum (fun k => (fastChoose n k : ℚ)*bTerm n k) (n+1)
def quadratic (n : ℕ) (m : ℚ) : ℚ := qa n*m^2 + qb n*m - 8*3^n

/-- Actual trifferent codes satisfy the finite rational quadratic. -/
theorem shortened_quadratic (h : Trifferent C) : quadratic n C.card ≤ 0 := by
  have H := sum_le_sum (s := (univ : Finset (Finset (Fin n)))) fun I _ => local_positive C I
  rw [sum_by_size n (fun k => aTerm n k * (C.card : ℚ)^2 + bTerm n k * C.card)] at H
  simp only [mul_add,← mul_assoc,sum_add_distrib,← sum_mul] at H
  have ha : (∑ k ∈ range (n+1), (n.choose k : ℚ)*aTerm n k) = qa n + 76 := by
    unfold qa
    rw [accum_eq]
    simp only [fastChoose_eq]
    ring
  have hb : (∑ k ∈ range (n+1), (n.choose k : ℚ)*bTerm n k) = qb n-(31/4)*2^n := by
    unfold qb
    rw [accum_eq]
    simp only [fastChoose_eq]
    ring
  rw [ha,hb] at H
  have hd : 0 ≤ (deviation C : ℚ) := by exact_mod_cast deviation_nonneg C
  unfold quadratic
  linarith only [H,signed_moment h,budget h,hd]


def thresholdLo : ℕ → ℕ
  | 23 => 11223
  | 24 => 16537
  | 25 => 24383
  | 26 => 35974
  | 27 => 53104
  | 28 => 78435
  | 29 => 115905
  | 30 => 171355
  | 31 => 253445
  | 32 => 375014
  | 33 => 555112
  | 34 => 822000
  | 35 => 1217624
  | 36 => 1804250
  | 37 => 2674330
  | 38 => 3965166
  | 39 => 5880705
  | 40 => 8723954
  | 41 => 12945170
  | _ => 0

set_option maxHeartbeats 24000000 in
set_option maxRecDepth 100000 in
theorem middle_guards (n : ℕ) (hn : 23 ≤ n) (hn' : n ≤ 41) :
    (n:ℚ)*(((thresholdLo n-1:ℕ):ℚ)*(2/3:ℚ)^n)^2 +
      9 * (((thresholdLo n-1:ℕ):ℚ)*(2/3:ℚ)^n) < 32 ∧
    0 ≤ qa n ∧ 0 ≤ 2*qa n*thresholdLo n + qb n ∧
    0 < quadratic n (thresholdLo n) := by
  interval_cases n <;> decide +kernel

theorem strict_shortened_middle (h : Trifferent C) (hn : 23 ≤ n) (hn' : n ≤ 41) :
    (n:ℚ)*density C^2 + 9*density C < 32 := by
  obtain ⟨hl,ha,hb,hq⟩ := middle_guards n hn hn'
  by_contra! bad
  have hm : thresholdLo n ≤ C.card := by
    by_contra! e
    have hcard : (C.card:ℚ) ≤ ((thresholdLo n-1:ℕ):ℚ) := by
      exact_mod_cast (show C.card ≤ thresholdLo n-1 by omega)
    have hd : density C ≤ ((thresholdLo n-1:ℕ):ℚ)*(2/3:ℚ)^n :=
      mul_le_mul_of_nonneg_right hcard (pow_nonneg (by norm_num) n)
    have H := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (density_bounds h).1 hd 2) (Nat.cast_nonneg (α := ℚ) n)
    linarith only [bad,H,hd,hl]
  have hmR : (thresholdLo n:ℚ) ≤ C.card := by exact_mod_cast hm
  have eq : quadratic n (C.card:ℚ) = quadratic n (thresholdLo n) +
      ((C.card:ℚ)-thresholdLo n)*(2*qa n*thresholdLo n + qb n) +
      qa n*((C.card:ℚ)-thresholdLo n)^2 := by unfold quadratic; ring
  have hh : 0 < quadratic n (C.card:ℚ) := by
    rw [eq]
    exact add_pos_of_pos_of_nonneg (add_pos_of_pos_of_nonneg hq
      (mul_nonneg (sub_nonneg.mpr hmR) hb)) (mul_nonneg ha (sq_nonneg _))
  exact (not_lt_of_ge (shortened_quadratic h)) hh

def denom (n : ℕ) (d c : ℚ) : ℚ := 8-d-c*(3/4:ℚ)^n*(8/(8-d-2*c*(3/4:ℚ)^n))

theorem lift_short (h : Trifferent C) {d c : ℚ} (hs : Supports d c)
    (cert : 0 < 8-d-2*c*(3/4:ℚ)^n ∧ 0 < denom n d c ∧
      (n:ℚ)*(8/denom n d c)^2 + 9*(8/denom n d c) < 32) :
    (n:ℚ)*density C^2 + 9*density C < 32 := by
  obtain ⟨hm,cap⟩ := density_bounds h
  have w := mul_nonneg hs.2.1 (pow_nonneg (by norm_num : (0:ℚ) ≤ 3/4) n)
  have le : density C ≤ 8/(8-d-2*c*(3/4:ℚ)^n) := by
    apply (le_div_iff₀ cert.1).mpr
    linarith only [shifted h hs,
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right cap hm) w]
  have le2 : density C ≤ 8 / denom n d c := by
    apply (le_div_iff₀ cert.2.1).mpr
    unfold denom
    linarith only [shifted h hs,
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right le hm) w]
  linarith only [cert.2.2,le2,mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hm le2 2)
    (Nat.cast_nonneg (α := ℚ) n)]

theorem lift_test (N A B m : ℚ) (ha : 0 < A) (hb : 9 < B) (hd : 0 ≤ N-A)
    (test : 32*A^2 < N*(B-9)^2 + 9*(B-9)*A) (hm : 0 ≤ m)
    (ineq : (N-A)*m^2 + B*m ≤ 32) : N*m^2 + 9*m < 32 := by
  by_contra! bad
  have mp : 0 < m := by
    by_contra! h
    have z : m = 0 := le_antisymm h hm
    norm_num [z] at bad
  have le : B-9 ≤ m*A := by
    apply (mul_le_mul_iff_right₀ mp).mp
    linarith only [bad,ineq]
  have t := pow_le_pow_left₀ (sub_nonneg.mpr hb.le) le 2
  have u := mul_le_mul_of_nonneg_left t hd
  have v := mul_le_mul_of_nonneg_right le (mul_nonneg (show 0 ≤ B by linarith) ha.le)
  have w := mul_le_mul_of_nonneg_right ineq (sq_nonneg A)
  linarith only [test,u,v,w]

set_option maxHeartbeats 16000000 in
theorem uniform_lift (h : Trifferent C) : (n:ℚ)*density C^2 + 9*density C < 32 := by
  obtain ⟨hm,cap⟩ := density_bounds h
  by_cases tiny : n ≤ 3
  · have hn : (n:ℚ) ≤ 3 := by exact_mod_cast tiny
    linarith only [cap,mul_le_mul hn (pow_le_pow_left₀ hm cap 2)
      (sq_nonneg _) (by norm_num : (0:ℚ) ≤ 3)]
  by_cases h7 : n ≤ 7
  · have hs : Supports (5/2) 2 := by
      apply support_test (5/2) 2 (by norm_num) (by norm_num)
      intro a ha
      interval_cases a <;> decide +kernel
    apply lift_short h hs
    interval_cases n <;> decide +kernel
  by_cases h9 : n ≤ 9
  · have hs : Supports 2 4 := by
      apply support_test 2 4 (by norm_num) (by norm_num)
      intro a ha
      interval_cases a <;> decide +kernel
    apply lift_short h hs
    interval_cases n <;> decide +kernel
  by_cases h12 : n ≤ 12
  · have hs : Supports (3/2) 8 := by
      apply support_test (3/2) 8 (by norm_num) (by norm_num)
      intro a ha
      interval_cases a <;> decide +kernel
    apply lift_short h hs
    interval_cases n <;> decide +kernel
  by_cases h15 : n ≤ 15
  · have hs : Supports 1 16 := by
      apply support_test 1 16 (by norm_num) (by norm_num)
      intro a ha
      interval_cases a <;> decide +kernel
    apply lift_short h hs
    interval_cases n <;> decide +kernel
  by_cases h22 : n ≤ 22
  · have hs : Supports 0 64 := by
      apply support_test 0 64 (by norm_num) (by norm_num)
      intro a ha
      interval_cases a <;> decide +kernel
    apply lift_short h hs
    interval_cases n <;> decide +kernel
  by_cases h41 : n ≤ 41
  · exact strict_shortened_middle h (by omega) h41
  by_cases med : n ≤ 81
  · have cert : 0 < 16 + pairAlpha n ∧ 9 < 32 - pairBeta n ∧
        0 ≤ (n:ℚ)-(16 + pairAlpha n) ∧
        32*(16 + pairAlpha n)^2 < (n:ℚ)*(32 - pairBeta n - 9)^2 +
          9*(32 - pairBeta n - 9)*(16 + pairAlpha n) := by
      interval_cases n <;> decide +kernel
    obtain ⟨a,b,c,d⟩ := cert
    exact lift_test _ _ _ _ a b c d hm (by linarith only [finite_pairs h,defect_nonneg C])
  have hn : (82:ℚ) ≤ n := by exact_mod_cast (show 82 ≤ n by omega)
  obtain ⟨ha,hb⟩ := threshold_coefficients n (by omega)
  apply lift_test n 26 24 _ (by norm_num) (by norm_num) (by linarith) (by linarith) hm
  linarith only [finite_size h,defect_nonneg C,
    mul_le_mul_of_nonneg_right ha (sq_nonneg (density C)),
    mul_le_mul_of_nonneg_right hb hm]

end Contact399

namespace Trifference
theorem uniform_lift (n : ℕ) (C : Finset (Fin n → Fin 3))
    (h : ∀ x ∈ C, ∀ y ∈ C, ∀ z ∈ C, x ≠ y → x ≠ z → y ≠ z →
      ∃ i, x i ≠ y i ∧ x i ≠ z i ∧ y i ≠ z i) :
    (n:ℝ)*(C.card * (2/3:ℝ)^n)^2 + (9:ℝ)*(C.card * (2/3:ℝ)^n) < 32 := by
  have q := Contact399.uniform_lift (C := C) h
  unfold Contact399.density at q
  have qr := (Rat.cast_lt (K := ℝ)).mpr q
  push_cast at qr
  exact qr

end Trifference
