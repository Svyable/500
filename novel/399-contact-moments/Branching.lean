module

public import Network

@[expose] public section

/-! Both sides have exponentially many distinct endpoints. -/
set_option autoImplicit false
namespace Contact399
open Finset
open scoped Classical
variable {n : ℕ} {B C Q : Finset (W n)} {x y q : W n}

noncomputable def neighbors (B Q : Finset (W n)) (x : W n) :=
  B.filter fun y => Live Q x y

noncomputable def endpoints (B Q : Finset (W n)) (q : W n) :=
  B.filter fun x => ∃ y ∈ B, Live Q x y ∧ q ∈ partners x y

theorem edge_price (h : Live Q x y) :
    (1404/1000:ℚ)^n * edge x y ≤ rho^n * 2^n := by
  have md := h.middle
  rw [edge,ite_eq_left md,← mul_pow]
  have he : (1404/1000:ℚ)^100 * 2^51 ≤ (rho*2)^100 := by unfold rho; decide +kernel
  apply le_of_pow_le_pow_left₀ (by decide : (100:ℕ) ≠ 0)
    (pow_nonneg (mul_nonneg (by unfold rho; norm_num) (by norm_num)) n)
  have k := pow_le_pow_left₀ (by norm_num : (0:ℚ) ≤ (1404/1000)^100*2^51) he n
  rw [mul_pow,← pow_mul,← pow_mul,← pow_mul,mul_comm n 100]
  rw [mul_pow,← pow_mul,← pow_mul,← pow_mul] at k
  apply le_trans _ k
  apply mul_le_mul_of_nonneg_left _ (pow_nonneg (by norm_num) _)
  exact pow_le_pow_right₀ (by norm_num) (by unfold Middle at md; omega)

theorem share_price (h : Live Q x y) :
    (1219/1000:ℚ)^n * share x y ≤ price n := by
  have md := h.middle
  have eq : price n = (9999/10000*rho^2)^n := by
    unfold price eps
    rw [mul_pow,← pow_mul,mul_comm n 2,pow_mul]
  rw [share,ite_eq_left md,eq]
  have he : (1219/1000:ℚ)^100 * (2/3)^49 ≤ (9999/10000*rho^2)^100 := by
    unfold rho
    decide +kernel
  apply le_of_pow_le_pow_left₀ (by decide : (100:ℕ) ≠ 0)
    (pow_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) _)
  have k := pow_le_pow_left₀ (by norm_num : (0:ℚ) ≤ (1219/1000)^100*(2/3)^49) he n
  rw [mul_pow,← pow_mul,← pow_mul,← pow_mul,mul_comm n 100]
  rw [mul_pow,← pow_mul,← pow_mul,← pow_mul] at k
  apply le_trans _ k
  exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (by norm_num) (by norm_num)
    (by unfold Middle at md; omega)) (pow_nonneg (by norm_num) _)

theorem Optimal.branch (opt : Optimal C B Q) (big : 10000000*rho^n ≤ density C) (mx : x ∈ B) :
    (1404/1000:ℚ)^n ≤ (neighbors B Q x).card := by
  have val := opt.vertex mx
  rw [← sum_filter] at val
  change _ ≤ 100000 * ∑ y ∈ neighbors B Q x, edge x y at val
  have aux : (1404/1000:ℚ)^n * (∑ y ∈ neighbors B Q x, edge x y) ≤
      (neighbors B Q x).card * (rho^n * (2:ℚ)^n) := by
    rw [mul_sum,← nsmul_eq_mul,← sum_const]
    exact sum_le_sum fun y hy => edge_price (mem_filter.mp hy).2
  have d : rho^n * (2:ℚ)^n ≤ ∑ y ∈ neighbors B Q x, edge x y := by
    linarith only [val,mul_le_mul_of_nonneg_right big (pow_nonneg (by norm_num : (0:ℚ) ≤ 2) n),
      mul_pos (rho_pos n) (pow_pos (by norm_num : (0:ℚ) < 2) n)]
  exact (mul_le_mul_iff_left₀ (mul_pos (rho_pos n) (pow_pos (by norm_num : (0:ℚ) < 2) n))).mp
    ((mul_le_mul_of_nonneg_left d (pow_nonneg (by norm_num) _)).trans aux)

theorem Optimal.matching (opt : Optimal C B Q) (hc : Trifferent C) (mq : q ∈ Q) :
    (1219/1000:ℚ)^n ≤ (endpoints B Q q).card := by
  have h : Trifferent B := fun u mu v mv w mw => hc u (opt.1 mu) v (opt.1 mv) w (opt.1 mw)
  let A := (1219/1000:ℚ)^n
  have row (x : W n) (mx : x ∈ B) :
      A * (∑ y ∈ B, if Live Q x y ∧ q ∈ partners x y then share x y else 0) ≤
      if x ∈ endpoints B Q q then price n else 0 := by
    split
    next e =>
      obtain ⟨y,my,live,m⟩ := (mem_filter.mp e).2
      rw [sum_eq_single_of_mem y my]
      · rw [ite_eq_left ⟨live,m⟩]
        exact share_price live
      intro z mz ne
      exact ite_eq_right fun z' => ne (matched h mx my live.distinct m mz
        (Live.distinct z'.1) z'.2)
    next e =>
      rw [sum_eq_zero,mul_zero]
      intro z mz
      exact ite_eq_right fun z' => e (mem_filter.mpr ⟨mx,z,mz,z'⟩)
  have aux := sum_le_sum row
  rw [← mul_sum,← sum_filter,sum_const,nsmul_eq_mul] at aux
  have p := mul_pos (eps_pos n) (pow_pos (rho_pos n) 2)
  have eq : B.filter (fun x => x ∈ endpoints B Q q) = endpoints B Q q :=
    by rw [filter_mem_eq_inter,inter_eq_right.mpr (show endpoints B Q q ⊆ B from filter_subset _ _)]
  rw [eq] at aux
  apply (mul_le_mul_iff_left₀ (show 0 < price n from p)).mp
  exact (mul_le_mul_of_nonneg_left (opt.mask mq) (pow_nonneg (by norm_num) _)).trans aux

end Contact399
