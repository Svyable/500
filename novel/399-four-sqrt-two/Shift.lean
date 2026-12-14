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

theorem column_bound (h : Trifferent C) (i : Fin n) (l u : ℚ)
    (low : l + roundedCap (n-1) ≤ (C.card:ℚ))
    (high : (C.card:ℚ) - 2*l ≤ u) :
    (∑ x ∈ C, ∑ y ∈ C, if x i = y i then (1:ℚ) else 0) ≤
      (l+u)*C.card-3*(l*u) := by
  let f := fun x : W n => x i
  let m := fun a : Fin 3 => ((C.filter fun x => f x = a).card : ℚ)
  have total : ∑ a, m a = C.card := by
    simpa [m] using sum_fiberwise C f (fun _ => (1:ℚ))
  have lower (a : Fin 3) : l ≤ m a := by
    have b : ((C.filter fun x => x i ≠ a).card:ℚ) ≤ roundedCap (n-1) := by
      exact_mod_cast delete_symbol h i a
    have split : m a + ((C.filter fun x => x i ≠ a).card:ℚ) = C.card := by
      unfold m f
      exact_mod_cast (show (C.filter (fun x => x i = a)).card + (C.filter (fun x => x i ≠ a)).card = C.card from card_filter_add_card_filter_not (fun x : W n => x i = a))
    linarith
  have upper (a : Fin 3) : m a ≤ u := by
    have t := sum_le_sum (s := (univ : Finset (Fin 3)).erase a) fun b _ => lower b
    have e := sum_erase_add (univ : Finset (Fin 3)) m (mem_univ a)
    rw [sum_const,card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin,nsmul_eq_mul] at t
    norm_num at t
    linarith
  have eq (x : W n) : (∑ y ∈ C, if x i = y i then (1:ℚ) else 0) = m (f x) := by
    rw [sum_boole]
    simp [m,f,eq_comm]
  have squares : (∑ x ∈ C, m (f x)) = ∑ a, (m a)^2 := by
    rw [← sum_fiberwise C f (fun x => m (f x))]
    apply sum_congr rfl
    intro a _
    rw [sum_congr rfl (fun x hx => congrArg m (mem_filter.mp hx).2),sum_const,nsmul_eq_mul]
    exact (sq (m a)).symm
  rw [sum_congr rfl (fun x _ => eq x),squares]
  have t := sum_le_sum (s := univ) (fun a _ =>
    (show (m a)^2 ≤ (l+u)*m a-l*u by
      linarith only [mul_nonneg (sub_nonneg.mpr (lower a)) (sub_nonneg.mpr (upper a))]))
  rw [sum_sub_distrib,← mul_sum,total,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,
      Nat.cast_ofNat] at t
  exact t

theorem affine_budget (h : Trifferent C) (l u : ℚ)
    (low : l + roundedCap (n-1) ≤ (C.card:ℚ))
    (high : (C.card:ℚ) - 2*l ≤ u) :
    -4*(C.card:ℚ)^2 - 10*n*((l+u)*C.card-3*(l*u)) ≤ 8*3^n-8*C.card*2^n := by
  have cols := sum_le_sum (s := univ) fun i _ => column_bound h i l u low high
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at cols
  have eq : (∑ x ∈ C, ∑ y ∈ C, ∑ i, if x i = y i then (1:ℚ) else 0) =
      ∑ i, ∑ x ∈ C, ∑ y ∈ C, if x i = y i then (1:ℚ) else 0 := by
    conv_rhs => rw [sum_comm]
    exact sum_congr rfl fun _ _ => sum_comm
  have q := sum_le_sum (s := C) fun x _ => sum_le_sum (s := C) fun y _ => pair_affine x y
  have swap (f : Finset (Fin n) → ℚ) :
      (∑ I, coll C I * f I) =
        ∑ x ∈ C, ∑ y ∈ C, ∑ I : Finset (Fin n),
          (if x ≠ y ∧ Agree I x y then (1:ℚ) else 0) * f I := by
    unfold coll
    simp only [sum_mul]
    rw [sum_comm]
    exact sum_congr rfl fun _ _ => sum_comm
  rw [← swap (fun I => (I.card:ℚ)-4)] at q
  simp only [sum_sub_distrib,← mul_sum,sum_const,nsmul_eq_mul,mul_comm (coll C _) _] at q
  have d : (0:ℚ) ≤ deviation C := by exact_mod_cast deviation_nonneg C
  linarith only [q,d,signed_moment h,eq,cols]

theorem eleven (F : Finset (W 11)) (h : Trifferent F) : F.card ≤ 135 := by
  by_contra! many
  have lo : (136:ℚ) ≤ F.card := by exact_mod_cast (show 136 ≤ F.card by omega)
  have hi : (F.card:ℚ) ≤ 141 := by
    have cap : F.card ≤ roundedCap 11 := by
      simpa using restrict_cap univ F (fun x hx y hy z hz xy xz yz => by
        obtain ⟨i,r⟩ := h x hx y hy z hz xy xz yz
        exact ⟨i,mem_univ _,r⟩)
    exact_mod_cast (cap.trans (by decide : roundedCap 11 ≤ 141))
  have q := affine_budget h 42 57 (by
    rw [show roundedCap (11-1) = 94 by decide]
    push_cast
    linarith) (by linarith)
  norm_num at q
  linarith only [q,lo,hi,pow_le_pow_left₀ (Nat.cast_nonneg _) hi 2]

theorem twelve (F : Finset (W 12)) (h : Trifferent F) : F.card ≤ 196 := by
  by_contra! many
  have lo : (197:ℚ) ≤ F.card := by exact_mod_cast (show 197 ≤ F.card by omega)
  have hi : (F.card:ℚ) ≤ 211 := by
    have cap : F.card ≤ roundedCap 12 := by
      simpa using restrict_cap univ F (fun x hx y hy z hz xy xz yz => by
        obtain ⟨i,r⟩ := h x hx y hy z hz xy xz yz
        exact ⟨i,mem_univ _,r⟩)
    exact_mod_cast (cap.trans (by decide : roundedCap 12 ≤ 211))
  have q := affine_budget h 56 99 (by
    rw [show roundedCap (12-1) = 141 by decide]
    push_cast
    linarith) (by linarith)
  norm_num at q
  linarith only [q,lo,hi,pow_le_pow_left₀ (Nat.cast_nonneg _) hi 2]

private theorem shifted_algebra (x m a b : ℚ) (hx : a ≤ x) (hm : 0 ≤ m)
    (ha : 0 < a+2) (hb : 0 < b)
    (test : 32*(a+2)^2 < (x+2)*b^2)
    (q : (x-a)*m^2+b*m ≤ 32) : (x+2)*m^2 < 32 := by
  by_contra! bad
  have mp : 0 < m := by
    by_contra! h
    have z : m = 0 := le_antisymm h hm
    norm_num [z] at bad
  have le : b ≤ (a+2)*m := by
    apply (mul_le_mul_iff_right₀ mp).mp
    linarith only [q,bad]
  have d := pow_le_pow_left₀ hb.le le 2
  have w := mul_le_mul_of_nonneg_left d (sub_nonneg.mpr hx)
  have v := mul_le_mul_of_nonneg_left le (mul_nonneg hb.le ha.le)
  linarith only [w,v,test,mul_le_mul_of_nonneg_left q (sq_nonneg (a+2))]

set_option maxHeartbeats 4000000 in
theorem strict_shift (h : Trifferent C) : ((n:ℚ)+2)*density C^2 < 32 := by
  have hm := (density_bounds h).1
  by_cases high : 42 ≤ n
  · have hx : (42:ℚ) ≤ n := by exact_mod_cast high
    obtain ⟨a,b⟩ := threshold_coefficients n (by omega)
    apply shifted_algebra _ _ 26 24 (by linarith) hm (by norm_num) (by norm_num) (by linarith)
    linarith only [finite_size h,defect_nonneg C,
      mul_le_mul_of_nonneg_right a (sq_nonneg (density C)),mul_le_mul_of_nonneg_right b hm]
  by_cases mid : 30 ≤ n
  · have hx : (30:ℚ) ≤ n := by exact_mod_cast mid
    have coef : alpha n ≤ 83/10 ∧ beta n ≤ 569/100 := by
      interval_cases n <;> decide +kernel
    apply shifted_algebra _ _ (243/10) (2631/100) (by linarith) hm (by norm_num) (by norm_num)
      (by linarith)
    linarith only [finite_signed h,defect_nonneg C,
      mul_le_mul_of_nonneg_right coef.1 (sq_nonneg (density C)),mul_le_mul_of_nonneg_right coef.2 hm]
  have finish (m : ℚ) (b : density C ≤ m) (q : ((n:ℚ)+2)*m^2 < 32) :
      ((n:ℚ)+2)*density C^2 < 32 :=
    lt_of_le_of_lt (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hm b 2)
      (add_nonneg (Nat.cast_nonneg n) (by norm_num))) q
  by_cases low : n ≤ 10
  · have cap : C.card ≤ roundedCap n := by
      simpa using restrict_cap univ C (fun x hx y hy z hz xy xz yz => by
        obtain ⟨i,r⟩ := h x hx y hy z hz xy xz yz
        exact ⟨i,mem_univ _,r⟩)
    apply finish ((roundedCap n:ℚ)*(2/3:ℚ)^n)
      (mul_le_mul_of_nonneg_right (by exact_mod_cast cap) (pow_nonneg (by norm_num) _))
    interval_cases n <;> decide +kernel
  by_cases el : n = 11
  · subst n
    apply finish (135*(2/3:ℚ)^11)
      (mul_le_mul_of_nonneg_right (by exact_mod_cast eleven C h) (pow_nonneg (by norm_num) _))
    decide +kernel
  by_cases eq : n = 12
  · subst n
    apply finish (196*(2/3:ℚ)^12)
      (mul_le_mul_of_nonneg_right (by exact_mod_cast twelve C h) (pow_nonneg (by norm_num) _))
    decide +kernel
  · have hn : 13 ≤ n := by omega
    apply finish _ (bootstrap h (bootstrap h (bootstrap h (bootstrap h (density_bounds h).2))))
    interval_cases n <;> decide +kernel

end Contact399

namespace Trifference
theorem four_sqrt_two_shift (n : ℕ) (C : Finset (Fin n → Fin 3))
    (h : ∀ x ∈ C, ∀ y ∈ C, ∀ z ∈ C, x ≠ y → x ≠ z → y ≠ z →
      ∃ i, x i ≠ y i ∧ x i ≠ z i ∧ y i ≠ z i) :
    Real.sqrt ((n:ℝ)+2) * (C.card * (2/3:ℝ)^n) < 4 * Real.sqrt 2 := by
  have q := Contact399.strict_shift (C := C) h
  unfold Contact399.density at q
  have qr := (Rat.cast_lt (K := ℝ)).mpr q
  push_cast at qr
  by_contra! bad
  have b := pow_le_pow_left₀ (mul_nonneg (by norm_num : (0:ℝ) ≤ 4) (Real.sqrt_nonneg _)) bad 2
  rw [mul_pow, mul_pow, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2),
    Real.sq_sqrt (add_nonneg (Nat.cast_nonneg n) (by norm_num))] at b
  linarith only [b,qr]
end Trifference
