module
public import AllLengths

@[expose] public section
set_option autoImplicit false
namespace Contact399
open Finset
open scoped Classical

variable {n : ℕ} {C : Finset (W n)}

theorem affine_floor (a : ℕ) : -4 - 10*(a:ℚ) ≤ ((a:ℚ)/2-4)*2^a := by
  by_cases ha : 8 ≤ a
  · have h : (8:ℚ) ≤ a := by exact_mod_cast ha
    exact le_trans (by linarith : -4 - 10*(a:ℚ) ≤ 0)
      (mul_nonneg (by linarith) (pow_nonneg (by norm_num) _))
  · interval_cases a <;> decide +kernel

theorem pair_affine (x y : W n) :
    -4 - 10*(∑ i, if x i = y i then (1:ℚ) else 0) ≤ ∑ I : Finset (Fin n),
      (if x ≠ y ∧ Agree I x y then (1:ℚ) else 0) * ((I.card:ℚ)-4) := by
  by_cases e : x = y
  · have pos : 0 ≤ ∑ i, if x i = y i then (1:ℚ) else 0 :=
      sum_nonneg fun i _ => by split <;> norm_num
    have zero : (∑ I : Finset (Fin n),
        (if x ≠ y ∧ Agree I x y then (1:ℚ) else 0) * ((I.card:ℚ)-4)) = 0 := by simp [e]
    rw [zero]
    linarith
  let s := univ.filter (fun i => x i = y i)
  have eq (I : Finset (Fin n)) : Agree I x y ↔ I ∈ s.powerset := by
    simp [s,mem_powerset,subset_iff,Agree]
  have ne : (x ≠ y) = True := propext (iff_true_intro e)
  simp only [ne,true_and,eq,ite_mul,one_mul,zero_mul,sum_ite_mem,univ_inter,signed_cube,sum_boole]
  exact affine_floor s.card

theorem delete_symbol (h : Trifferent C) (i : Fin n) (a : Fin 3) :
    (C.filter fun y => y i ≠ a).card ≤ roundedCap (n-1) := by
  have cap : (C.filter fun y => y i ≠ a).card ≤ roundedCap (univ.erase i).card := by
    apply restrict_cap
    intro x hx y hy z hz xy xz yz
    obtain ⟨mx,ax⟩ := mem_filter.mp hx
    obtain ⟨my,ay⟩ := mem_filter.mp hy
    obtain ⟨mz,az⟩ := mem_filter.mp hz
    obtain ⟨j,r⟩ := h x mx y my z mz xy xz yz
    have ne : j ≠ i := by
      rintro rfl
      exact three _ _ _ _ ax ay az r
    exact ⟨j,mem_erase.mpr ⟨ne,mem_univ _⟩,r⟩
  simpa [card_erase_of_mem] using cap

theorem twelve (F : Finset (W 12)) (h : Trifferent F) : F.card ≤ 203 := by
  by_contra! many
  have lo : (204:ℚ) ≤ F.card := by exact_mod_cast (show 204 ≤ F.card by omega)
  have hi : (F.card:ℚ) ≤ 211 := by
    have cap : F.card ≤ roundedCap 12 := by
      simpa using restrict_cap univ F (fun x hx y hy z hz xy xz yz => by
        obtain ⟨i,r⟩ := h x hx y hy z hz xy xz yz
        exact ⟨i,mem_univ _,r⟩)
    exact_mod_cast (cap.trans (by decide : roundedCap 12 ≤ 211))
  have freq (x : W 12) (i : Fin 12) :
      (∑ y ∈ F, if x i = y i then (1:ℚ) else 0) ≤ 78 := by
    let d := fun a : Fin 3 => ((F.filter fun y => y i ≠ a).card : ℚ)
    have bound (a : Fin 3) : d a ≤ 141 := by
      exact_mod_cast ((delete_symbol h i a).trans (by decide : roundedCap (12-1) ≤ 141))
    have repr (a : Fin 3) : d a = ∑ y ∈ F, if y i ≠ a then (1:ℚ) else 0 := by
      rw [sum_boole]; rfl
    obtain ⟨a,b,ab,ax,bx⟩ : ∃ a b : Fin 3, a ≠ b ∧ a ≠ x i ∧ b ≠ x i := by
      generalize x i = t
      revert t
      decide
    have point (y : W 12) :
        1 + (if x i = y i then (1:ℚ) else 0) ≤
        (if y i ≠ a then (1:ℚ) else 0) + (if y i ≠ b then (1:ℚ) else 0) := by
      split_ifs <;> first | omega | norm_num
    have q := sum_le_sum (s := F) fun y _ => point y
    rw [sum_add_distrib,sum_add_distrib,← repr,← repr,sum_const,nsmul_eq_mul] at q
    linarith only [q,lo,bound a,bound b]
  have per (x : W 12) :
      (-4:ℚ)*F.card - 10*(12*78) ≤ ∑ y ∈ F, ∑ I : Finset (Fin 12),
        (if x ≠ y ∧ Agree I x y then (1:ℚ) else 0) * ((I.card:ℚ)-4) := by
    have q := sum_le_sum (s := F) fun y _ => pair_affine x y
    rw [sum_sub_distrib,← mul_sum,sum_const,nsmul_eq_mul,sum_comm] at q
    have u := sum_le_sum (s := univ) fun i _ => freq x i
    simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat] at u
    linarith only [q,u]
  have b := sum_le_sum (s := F) fun x _ => per x
  have swap (f : Finset (Fin 12) → ℚ) :
      (∑ I, coll F I * f I) =
        ∑ x ∈ F, ∑ y ∈ F, ∑ I : Finset (Fin 12),
          (if x ≠ y ∧ Agree I x y then (1:ℚ) else 0) * f I := by
    unfold coll
    simp only [sum_mul]
    rw [sum_comm]
    exact sum_congr rfl fun _ _ => sum_comm
  rw [← swap (fun I => (I.card:ℚ)-4)] at b
  simp only [sum_const,nsmul_eq_mul,mul_comm (coll F _) _] at b
  have d : (0:ℚ) ≤ deviation F := by exact_mod_cast deviation_nonneg F
  linarith only [b,d,signed_moment h,lo,hi,pow_le_pow_left₀ (Nat.cast_nonneg _) hi 2]

private theorem shifted_algebra (x m a b : ℚ) (hx : a ≤ x) (hm : 0 ≤ m)
    (ha : 0 < a+1) (hb : 0 < b)
    (test : 32*(a+1)^2 < (x+1)*b^2)
    (q : (x-a)*m^2+b*m ≤ 32) : (x+1)*m^2 < 32 := by
  by_contra! bad
  have mp : 0 < m := by
    by_contra! h
    have z : m = 0 := le_antisymm h hm
    norm_num [z] at bad
  have le : b ≤ (a+1)*m := by
    apply (mul_le_mul_iff_right₀ mp).mp
    linarith only [q,bad]
  have d := pow_le_pow_left₀ hb.le le 2
  have w := mul_le_mul_of_nonneg_left d (sub_nonneg.mpr hx)
  have v := mul_le_mul_of_nonneg_left le (mul_nonneg hb.le ha.le)
  linarith only [w,v,test,mul_le_mul_of_nonneg_left q (sq_nonneg (a+1))]

set_option maxHeartbeats 4000000 in
theorem strict_shift (h : Trifferent C) : ((n:ℚ)+1)*density C^2 < 32 := by
  have hm := (density_bounds h).1
  by_cases high : 40 ≤ n
  · have hx : (40:ℚ) ≤ n := by exact_mod_cast high
    obtain ⟨a,b⟩ := threshold_coefficients n (by omega)
    apply shifted_algebra _ _ 26 24 (by linarith) hm (by norm_num) (by norm_num) (by linarith)
    linarith only [finite_size h,defect_nonneg C,
      mul_le_mul_of_nonneg_right a (sq_nonneg (density C)),mul_le_mul_of_nonneg_right b hm]
  by_cases mid : 30 ≤ n
  · have hx : (30:ℚ) ≤ n := by exact_mod_cast mid
    have coef : alpha n ≤ 83/10 ∧ beta n ≤ 57/10 := by
      interval_cases n <;> decide +kernel
    apply shifted_algebra _ _ (243/10) (263/10) (by linarith) hm (by norm_num) (by norm_num)
      (by linarith)
    linarith only [finite_signed h,defect_nonneg C,
      mul_le_mul_of_nonneg_right coef.1 (sq_nonneg (density C)),mul_le_mul_of_nonneg_right coef.2 hm]
  have finish (m : ℚ) (b : density C ≤ m) (q : ((n:ℚ)+1)*m^2 < 32) :
      ((n:ℚ)+1)*density C^2 < 32 :=
    lt_of_le_of_lt (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hm b 2)
      (add_nonneg (Nat.cast_nonneg n) zero_le_one)) q
  by_cases low : n ≤ 11
  · have cap : C.card ≤ roundedCap n := by
      simpa using restrict_cap univ C (fun x hx y hy z hz xy xz yz => by
        obtain ⟨i,r⟩ := h x hx y hy z hz xy xz yz
        exact ⟨i,mem_univ _,r⟩)
    apply finish ((roundedCap n:ℚ)*(2/3:ℚ)^n)
      (mul_le_mul_of_nonneg_right (by exact_mod_cast cap) (pow_nonneg (by norm_num) _))
    interval_cases n <;> decide +kernel
  by_cases eq : n = 12
  · subst n
    apply finish (203*(2/3:ℚ)^12)
      (mul_le_mul_of_nonneg_right (by exact_mod_cast twelve C h) (pow_nonneg (by norm_num) _))
    decide +kernel
  · have hn : 13 ≤ n := by omega
    apply finish _ (bootstrap h (bootstrap h (bootstrap h (density_bounds h).2)))
    interval_cases n <;> decide +kernel

end Contact399

namespace Trifference
theorem four_sqrt_two_shift (n : ℕ) (C : Finset (Fin n → Fin 3))
    (h : ∀ x ∈ C, ∀ y ∈ C, ∀ z ∈ C, x ≠ y → x ≠ z → y ≠ z →
      ∃ i, x i ≠ y i ∧ x i ≠ z i ∧ y i ≠ z i) :
    Real.sqrt ((n:ℝ)+1) * (C.card * (2/3:ℝ)^n) < 4 * Real.sqrt 2 := by
  have q := Contact399.strict_shift (C := C) h
  unfold Contact399.density at q
  have qr := (Rat.cast_lt (K := ℝ)).mpr q
  push_cast at qr
  by_contra! bad
  have b := pow_le_pow_left₀ (mul_nonneg (by norm_num : (0:ℝ) ≤ 4) (Real.sqrt_nonneg _)) bad 2
  rw [mul_pow, mul_pow, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2),
    Real.sq_sqrt (add_nonneg (Nat.cast_nonneg n) zero_le_one)] at b
  linarith only [b,qr]
end Trifference
