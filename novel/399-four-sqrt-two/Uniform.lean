module

public import PairBudget

@[expose] public section

/-! Uniform linear saving in the normalized trifference bound. -/
set_option autoImplicit false
namespace Contact399
open Finset
open scoped Classical
variable {n : ℕ} {C : Finset (W n)}

theorem subset_moment (s : Finset (Fin n)) :
    (∑ I ∈ s.powerset, (I.card : ℚ)) = (s.card : ℚ) / 2 * 2^s.card := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    have ne (I : Finset (Fin n)) (h : I ∈ s.powerset) : i ∉ I :=
      fun e => hi (mem_powerset.mp h e)
    have inj : Set.InjOn (fun I : Finset (Fin n) => insert i I) (↑s.powerset : Set (Finset (Fin n))) := by
      intro I mi J mj eq
      simpa [ne I mi,ne J mj] using congrArg (fun t : Finset (Fin n) => t.erase i) eq
    have disj : Disjoint s.powerset (s.powerset.image (insert i)) := by
      rw [disjoint_left]
      intro I m h
      obtain ⟨J,_,rfl⟩ := mem_image.mp h
      exact ne _ m (mem_insert_self ..)
    rw [powerset_insert,sum_union disj,sum_image inj,card_insert_of_notMem hi]
    have eq (I : Finset (Fin n)) (m : I ∈ s.powerset) :
        ((insert i I : Finset _).card : ℚ) = (I.card : ℚ) + 1 := by
      rw [card_insert_of_notMem (ne I m),Nat.cast_add,Nat.cast_one]
    rw [sum_congr rfl eq,sum_add_distrib,ih,sum_const,nsmul_eq_mul,card_powerset,
      Nat.cast_pow,Nat.cast_ofNat,pow_succ,Nat.cast_add,Nat.cast_one]
    ring

def Supports (d c : ℚ) : Prop :=
  0 ≤ d ∧ 0 ≤ c ∧ ∀ a : ℕ, -c ≤ ((a:ℚ)/2 - 4 + d) * 2^a

theorem support_test (d c : ℚ) (hd : 0 ≤ d) (hc : 0 ≤ c)
    (small : ∀ a : ℕ, a < 8 → -c ≤ ((a:ℚ)/2 - 4 + d) * 2^a) : Supports d c := by
  refine ⟨hd,hc,fun a => ?_⟩
  by_cases ha : a < 8
  · exact small a ha
  have big : (8:ℚ) ≤ a := by exact_mod_cast le_of_not_gt ha
  exact le_trans (neg_nonpos.mpr hc)
    (mul_nonneg (by linarith) (pow_nonneg (by norm_num) _))

theorem support_pair {d c : ℚ} (hs : Supports d c) (x y : W n) :
    -c ≤ ∑ I : Finset (Fin n), (if x ≠ y ∧ Agree I x y then (1:ℚ) else 0) *
      ((I.card : ℚ) - 4 + d) := by
  by_cases e : x = y
  · simpa [e] using neg_nonpos.mpr hs.2.1
  let s := univ.filter (fun i => x i = y i)
  have eq (I : Finset (Fin n)) : Agree I x y ↔ I ∈ s.powerset := by
    simp [s,mem_powerset,subset_iff,Agree]
  have ne : (x ≠ y) = True := propext (iff_true_intro e)
  simp only [ne,true_and,eq,ite_mul,one_mul,zero_mul,sum_ite_mem,univ_inter]
  rw [sum_add_distrib,sum_sub_distrib,subset_moment,sum_const,sum_const,
    nsmul_eq_mul,nsmul_eq_mul,card_powerset,Nat.cast_pow,Nat.cast_ofNat]
  linarith only [hs.2.2 s.card]

/-- Shift the signed moment by a multiple of the collision count, then use occupancy. -/
theorem shifted (h : Trifferent C) {d c : ℚ} (hs : Supports d c) :
    (8-d)*density C ≤ 8 + c * (3/4:ℚ)^n * density C^2 := by
  have cap : (∑ I, coll C I) ≤ (C.card : ℚ) * 2^n := by
    have all : (∑ I, coll C I) = ∑ q, (((box C q).card : ℚ)^2 - (box C q).card) := by
      simpa only [true_and,ite_true,box] using
        exchange C Avoids (fun _ => True) (by simpa only [true_and] using (avoid_count (n := n)))
    rw [all,← incidence C]
    apply sum_le_sum
    intro q _
    have := box_size h q
    interval_cases (box C q).card <;> norm_num
  have swap (f : Finset (Fin n) → ℚ) :
      (∑ I, coll C I * f I) =
        ∑ x ∈ C, ∑ y ∈ C, ∑ I : Finset (Fin n),
          (if x ≠ y ∧ Agree I x y then (1:ℚ) else 0) * f I := by
    unfold coll
    simp only [sum_mul]
    rw [sum_comm]
    exact sum_congr rfl fun _ _ => sum_comm
  have bound := sum_le_sum (s := C) fun x _ => sum_le_sum (s := C) fun y _ => support_pair hs x y
  rw [← swap (fun I => (I.card : ℚ) - 4 + d)] at bound
  simp only [sum_const,nsmul_eq_mul,mul_add,sum_add_distrib,← sum_mul] at bound
  have raw : (8-d) * ((C.card:ℚ) * 2^n) ≤ 8 * 3^n + c * (C.card:ℚ)^2 := by
    have nz : (0:ℚ) ≤ deviation C := by exact_mod_cast deviation_nonneg C
    have high := signed_moment h
    have flip (I : Finset (Fin n)) : ((I.card:ℚ)-4)*coll C I = coll C I*((I.card:ℚ)-4) := mul_comm _ _
    rw [sum_congr rfl (fun I _ => flip I)] at high
    linarith only [bound,high,nz,mul_le_mul_of_nonneg_left cap hs.1]
  have f : 3^n * density C = (C.card : ℚ) * 2^n := by
    unfold density
    rw [mul_left_comm,← mul_pow]
    norm_num
  have g (a : ℚ) :
      3^n * a^n * density C ^ 2 = (C.card : ℚ)^2 * (3 * a * (2/3:ℚ)^2)^n := by
    unfold density
    rw [mul_pow,mul_pow,mul_pow,← pow_mul,← pow_mul]
    ring
  have g3 := g (3/4)
  norm_num at g3
  apply (mul_le_mul_iff_right₀ (pow_pos (by norm_num : (0:ℚ) < 3) n)).mp
  linarith only [raw,f,congrArg (fun t : ℚ => d*t) f,congrArg (fun t : ℚ => c*t) g3]

theorem short_bound (h : Trifferent C) {d c : ℚ} (hs : Supports d c)
    (cert : 0 < 8-d-2*c*(3/4:ℚ)^n ∧
      (n:ℚ)*(8/(8-d-2*c*(3/4:ℚ)^n))^2 + 5*(8/(8-d-2*c*(3/4:ℚ)^n)) < 32) :
    (n:ℚ)*density C^2 + 5*density C < 32 := by
  obtain ⟨hm,cap⟩ := density_bounds h
  have w := mul_nonneg hs.2.1 (pow_nonneg (by norm_num : (0:ℚ) ≤ 3/4) n)
  have le : density C ≤ 8/(8-d-2*c*(3/4:ℚ)^n) := by
    apply (le_div_iff₀ cert.1).mpr
    linarith only [shifted h hs,
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right cap hm) w]
  linarith only [cert.2,le,mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hm le 2)
    (Nat.cast_nonneg (α := ℚ) n)]

theorem saving_test (N A B m : ℚ) (ha : 0 < A) (hb : 5 < B) (hd : 0 ≤ N-A)
    (test : 32*A^2 < N*(B-5)^2 + 5*(B-5)*A) (hm : 0 ≤ m)
    (ineq : (N-A)*m^2 + B*m ≤ 32) : N*m^2 + 5*m < 32 := by
  by_contra! bad
  have mp : 0 < m := by
    by_contra! h
    have z : m = 0 := le_antisymm h hm
    norm_num [z] at bad
  have le : B-5 ≤ m*A := by
    apply (mul_le_mul_iff_right₀ mp).mp
    linarith only [bad,ineq]
  have t := pow_le_pow_left₀ (sub_nonneg.mpr hb.le) le 2
  have u := mul_le_mul_of_nonneg_left t hd
  have v := mul_le_mul_of_nonneg_right le (mul_nonneg (show 0 ≤ B by linarith) ha.le)
  have w := mul_le_mul_of_nonneg_right ineq (sq_nonneg A)
  linarith only [test,u,v,w]

set_option maxHeartbeats 8000000 in
theorem uniform_saving (h : Trifferent C) : (n:ℚ)*density C^2 + 5*density C < 32 := by
  obtain ⟨hm,cap⟩ := density_bounds h
  by_cases tiny : n ≤ 4
  · have hn : (n:ℚ) ≤ 4 := by exact_mod_cast tiny
    linarith only [cap,mul_le_mul hn (pow_le_pow_left₀ hm cap 2)
      (sq_nonneg _) (by norm_num : (0:ℚ) ≤ 4)]
  by_cases h13 : n ≤ 13
  · have hs : Supports 2 4 := by
      apply support_test 2 4 (by norm_num) (by norm_num)
      intro a ha
      interval_cases a <;> decide +kernel
    apply short_bound h hs
    interval_cases n <;> decide +kernel
  by_cases h18 : n ≤ 18
  · have hs : Supports 1 16 := by
      apply support_test 1 16 (by norm_num) (by norm_num)
      intro a ha
      interval_cases a <;> decide +kernel
    apply short_bound h hs
    interval_cases n <;> decide +kernel
  by_cases h25 : n ≤ 25
  · have hs : Supports 0 64 := by
      apply support_test 0 64 (by norm_num) (by norm_num)
      intro a ha
      interval_cases a <;> decide +kernel
    apply short_bound h hs
    interval_cases n <;> decide +kernel
  by_cases med : n ≤ 53
  · have cert : 0 < 16 + pairAlpha n ∧ 5 < 32 - pairBeta n ∧
        0 ≤ (n:ℚ)-(16 + pairAlpha n) ∧
        32*(16 + pairAlpha n)^2 < (n:ℚ)*(32 - pairBeta n - 5)^2 +
          5*(32 - pairBeta n - 5)*(16 + pairAlpha n) := by
      interval_cases n <;> decide +kernel
    obtain ⟨a,b,c,d⟩ := cert
    exact saving_test _ _ _ _ a b c d hm (by linarith only [finite_pairs h,defect_nonneg C])
  have hn : (54:ℚ) ≤ n := by exact_mod_cast (show 54 ≤ n by omega)
  obtain ⟨ha,hb⟩ := threshold_coefficients n (by omega)
  apply saving_test n 26 24 _ (by norm_num) (by norm_num) (by linarith) (by linarith) hm
  linarith only [finite_size h,defect_nonneg C,
    mul_le_mul_of_nonneg_right ha (sq_nonneg (density C)),
    mul_le_mul_of_nonneg_right hb hm]

theorem all_sizes (h : Trifferent C) : (n:ℚ)*density C^2 < 32 := by
  linarith only [uniform_saving h,(density_bounds h).1]

end Contact399

namespace Trifference
theorem four_sqrt_two_all (n : ℕ) (C : Finset (Fin n → Fin 3))
    (h : ∀ x ∈ C, ∀ y ∈ C, ∀ z ∈ C, x ≠ y → x ≠ z → y ≠ z →
      ∃ i, x i ≠ y i ∧ x i ≠ z i ∧ y i ≠ z i) :
    Real.sqrt n * (C.card * (2/3:ℝ)^n) < 4 * Real.sqrt 2 := by

  have q := Contact399.all_sizes (C := C) h
  unfold Contact399.density at q
  have qr := (Rat.cast_lt (K := ℝ)).mpr q
  push_cast at qr
  by_contra! bad
  have b := pow_le_pow_left₀ (mul_nonneg (by norm_num : (0:ℝ) ≤ 4) (Real.sqrt_nonneg _)) bad 2
  rw [mul_pow, mul_pow, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2),
    Real.sq_sqrt (Nat.cast_nonneg n)] at b
  linarith only [b,qr]

end Trifference
