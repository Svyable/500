module

public import Signed

@[expose] public section

/-! Charge low-order collisions to the actual agreement set of each ordered pair. -/
set_option autoImplicit false
namespace Contact399
open Finset
open scoped Classical
variable {n : ℕ} {C : Finset (W n)}

theorem envelope (a : ℕ) : mass a ≤ 76 + (2:ℚ)^a / 4 := by
  by_cases ha : 9 ≤ a
  · induction a, ha using Nat.le_induction with
    | base => decide +kernel
    | succ a ha ih =>
      have h : (9:ℚ) ≤ a := by exact_mod_cast ha
      have u := sub_nonneg.mpr h
      unfold mass at *
      rw [Nat.cast_add,Nat.cast_one,pow_succ]
      linarith only [ih,u,sq_nonneg ((a:ℚ)-9),mul_nonneg u (sq_nonneg ((a:ℚ)-9))]
  · interval_cases a <;> decide +kernel

theorem pair_charge (x y : W n) :
    (∑ I : Finset (Fin n), (if x ≠ y ∧ Agree I x y then (1:ℚ) else 0) * loss 4 I.card) ≤
      76 + (∑ I : Finset (Fin n), if x ≠ y ∧ Agree I x y then (1:ℚ) else 0) / 4 := by
  by_cases e : x = y
  · simp [e]
  let s := univ.filter (fun i => x i = y i)
  have eq (I : Finset (Fin n)) : Agree I x y ↔ I ∈ s.powerset := by
    simp [s,mem_powerset,subset_iff,Agree]
  have ne : (x ≠ y) = True := propext (iff_true_intro e)
  simp only [ne,true_and,eq,ite_mul,one_mul,zero_mul,
    sum_ite_mem,univ_inter,sum_const,nsmul_eq_mul,mul_one,card_powerset,
    Nat.cast_pow,Nat.cast_ofNat,count_loss]
  exact envelope s.card

theorem budget (h : Trifferent C) :
    (∑ I, coll C I * loss 4 I.card) ≤ 76 * (C.card : ℚ)^2 + C.card * 2^n / 4 := by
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
  have bound := sum_le_sum (s := C) fun x _ => sum_le_sum (s := C) fun y _ => pair_charge x y
  have one := swap (fun _ => 1)
  simp only [mul_one] at one
  simp only [sum_add_distrib,div_eq_mul_inv,← sum_mul,← one,sum_const,nsmul_eq_mul] at bound
  rw [swap (fun I => loss 4 I.card)]
  linarith only [bound,cap]

theorem local_cost (C : Finset (W n)) (I : Finset (Fin n)) :
    ((I.card : ℚ) - 4) * ((C.card : ℚ)^2 * (1/3:ℚ)^I.card) ≤
    ((I.card : ℚ) - 4) * coll C I +
    (((I.card : ℚ) - 4) / 2 * U C.card n I.card +
     ((I.card : ℚ) - 4) / 2 * V C.card n I.card) +
    coll C I * loss 4 I.card + (((C.card : ℚ)^2 * (24/29:ℚ)^n + C.card * (29/24:ℚ)^n)/2) *
      loss 4 I.card := by
  have hu : 0 ≤ (C.card : ℚ)^2 * (24/29:ℚ)^n :=
    mul_nonneg (sq_nonneg _) (pow_nonneg (by norm_num) _)
  have hv : 0 ≤ (C.card : ℚ) * (29/24:ℚ)^n :=
    mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (by norm_num) _)
  by_cases h : 4 ≤ I.card
  · have ht := tilt (coll_range C I).1 (projection C I)
      (show 0 ≤ U C.card n I.card from mul_nonneg hu (pow_nonneg (by norm_num) _))
      (show 0 ≤ V C.card n I.card from mul_nonneg hv (pow_nonneg (by norm_num) _))
      (by
        unfold U V
        calc
          _ = (C.card : ℚ)^3 * ((24/29:ℚ)^n * (29/24:ℚ)^n) *
                ((5/9:ℚ)^I.card * (3/5:ℚ)^I.card) := by ring
          _ = _ := by rw [← mul_pow,← mul_pow]; norm_num; ring)
    have p : (4:ℚ) ≤ I.card := by exact_mod_cast h
    rw [show loss 4 I.card = 0 by simp [loss,Nat.sub_eq_zero_of_le h]]
    linarith only [mul_le_mul_of_nonneg_left ht (sub_nonneg.mpr p)]
  · have p : (I.card:ℚ) ≤ 4 := by exact_mod_cast (le_of_not_ge h : I.card ≤ 4)
    have pu : (5/9:ℚ)^I.card ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    have pv : (3/5:ℚ)^I.card ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    have u := mul_le_mul_of_nonneg_left pu hu
    have v := mul_le_mul_of_nonneg_left pv hv
    have b : 0 ≤ (C.card:ℚ)^2 * (1/3:ℚ)^I.card :=
      mul_nonneg (sq_nonneg _) (pow_nonneg (by norm_num) _)
    unfold U V loss
    rw [Nat.cast_sub (le_of_not_ge h)]
    norm_num
    have q := sub_nonneg.mpr p
    linarith only [mul_le_mul_of_nonneg_left u q,mul_le_mul_of_nonneg_left v q,
      mul_nonneg q b]

set_option maxHeartbeats 1200000 in
theorem lower_pairs (h : Trifferent C) :
    ((n : ℚ) / 4 - 4) * (C.card : ℚ)^2 * (4/3:ℚ)^n ≤
      (∑ I, ((I.card : ℚ) - 4) * coll C I) +
      ((n * (5/14:ℚ) - 4)/2 * (C.card : ℚ)^2 * (24/29:ℚ)^n * (14/9:ℚ)^n +
        (n * (3/8:ℚ) - 4)/2 * C.card * (29/24:ℚ)^n * (8/5:ℚ)^n) +
      76 * (C.card : ℚ)^2 + C.card * 2^n / 4 + (((C.card : ℚ)^2 * (24/29:ℚ)^n + C.card * (29/24:ℚ)^n)/2) *
        mass n := by
  have he := sum_le_sum (s := univ) fun I _ => local_cost C I
  have s (z : ℚ) : (∑ I : Finset (Fin n), z^I.card) = (1 + z)^n := by
    simpa using series (univ : Finset (Fin n)) z
  have f : (∑ I : Finset (Fin n), (I.card : ℚ) * (1/3:ℚ)^I.card) =
      (n : ℚ) / 4 * (4/3:ℚ)^n := by simpa using first (univ : Finset (Fin n))
  have lhs (I : Finset (Fin n)) :
      ((I.card : ℚ) - 4) * ((C.card : ℚ)^2 * (1/3:ℚ)^I.card) =
      (C.card : ℚ)^2 * ((I.card : ℚ) * (1/3:ℚ)^I.card) -
      4 * (C.card : ℚ)^2 * (1/3:ℚ)^I.card := by ring
  rw [sum_congr rfl (fun I _ => lhs I),sum_sub_distrib,← mul_sum,← mul_sum,f,s] at he

  have eu (I : Finset (Fin n)) :
      ((I.card : ℚ)-4)/2 * U C.card n I.card =
      ((C.card : ℚ)^2 * (24/29:ℚ)^n / 2) * ((I.card : ℚ) * (5/9:ℚ)^I.card) -
      (2 * (C.card : ℚ)^2 * (24/29:ℚ)^n) * (5/9:ℚ)^I.card := by unfold U; ring
  have ev (I : Finset (Fin n)) :
      ((I.card : ℚ)-4)/2 * V C.card n I.card =
      ((C.card : ℚ) * (29/24:ℚ)^n / 2) * ((I.card : ℚ) * (3/5:ℚ)^I.card) -
      (2 * (C.card : ℚ) * (29/24:ℚ)^n) * (3/5:ℚ)^I.card := by unfold V; ring
  have fm := count_loss (univ : Finset (Fin n))
  have f5 := first5 (univ : Finset (Fin n))
  have f3 := first3 (univ : Finset (Fin n))
  simp only [powerset_univ,card_univ,Fintype.card_fin] at fm f5 f3
  simp only [eu,ev,sum_add_distrib,sum_sub_distrib,← mul_sum,s,f5,f3,fm] at he
  norm_num at he ⊢
  linarith only [he,budget h]

def pairAlpha (n : ℕ) : ℚ :=
  2 * (n * (5/14:ℚ) - 4) * (28/29:ℚ)^n +
    304 * (3/4:ℚ)^n + 2 * (18/29:ℚ)^n * mass n

def pairBeta (n : ℕ) : ℚ :=
  2 * (n * (3/8:ℚ) - 4) * (29/30:ℚ)^n + 2 * (29/48:ℚ)^n * mass n + 1

set_option maxHeartbeats 2400000 in
theorem finite_pairs (h : Trifferent C) :
    ((n : ℚ) - 16) * density C ^ 2 + 32 * density C + defect C ≤
      32 + pairAlpha n * density C ^ 2 + pairBeta n * density C := by
  have dh : defect C * (2 * 3^n) = (deviation C : ℚ) := by
    exact div_mul_cancel₀ _ (ne_of_gt (mul_pos (by norm_num) (pow_pos (by norm_num) _)))
  have low := lower_pairs h
  have high := signed_moment h
  have f : 3^n * density C = (C.card : ℚ) * 2^n := by
    unfold density
    rw [mul_left_comm,← mul_pow]
    norm_num
  have g (a : ℚ) :
      3^n * a^n * density C ^ 2 = (C.card : ℚ)^2 * (3 * a * (2/3:ℚ)^2)^n := by
    unfold density
    rw [mul_pow,mul_pow,mul_pow,← pow_mul,← pow_mul]
    ring
  have g1 := g 1
  have g2 := g (28/29)
  have g3 := g (3/4)
  have g5 := g (18/29)
  have lin (r : ℚ) : 3^n * r^n * density C = C.card * (2*r)^n := by
    rw [mul_right_comm,f,mul_assoc,mul_pow (2:ℚ) r]
  have g4 := lin (29/30)
  have g6 := lin (29/48)
  norm_num at g1 g2 g3 g4 g5 g6
  have eq : (24/29:ℚ)^n * (14/9:ℚ)^n = (112/87:ℚ)^n := by rw [← mul_pow]; norm_num
  have eq' : (29/24:ℚ)^n * (8/5:ℚ)^n = (29/15:ℚ)^n := by rw [← mul_pow]; norm_num
  rw [mul_assoc (_ * (C.card : ℚ)^2) ((24/29:ℚ)^n),eq,
      mul_assoc (_ * (C.card : ℚ)) ((29/24:ℚ)^n),eq'] at low
  unfold pairAlpha pairBeta
  apply (mul_le_mul_iff_right₀ (pow_pos (by norm_num : (0:ℚ) < 3) n)).mp
  linarith only [low,high,dh,f,g1,g2,g4,
    congrArg (fun x : ℚ => n*x) g1,congrArg (fun x : ℚ => n*x) g2,
    congrArg (fun x : ℚ => n*x) g4,g3,
    congrArg (fun x : ℚ => mass n*x) g5,congrArg (fun x : ℚ => mass n*x) g6]

theorem cross (N A B m : ℚ) (ha : 0 < A) (hb : 24 ≤ B) (hd : -4 ≤ N-A)
    (test : 32*A^2 < N*B^2) (hm : 0 ≤ m) (cap : m ≤ 2)
    (ineq : (N-A)*m^2 + B*m ≤ 32) : N*m^2 < 32 := by
  by_contra! bad
  have mp : 0 < m := by
    by_contra! h
    have z : m = 0 := le_antisymm h hm
    norm_num [z] at bad
  let r := B/A
  have eq : r*A = B := div_mul_cancel₀ _ ha.ne'
  have le : r ≤ m := by
    apply (div_le_iff₀ ha).mpr
    apply (mul_le_mul_iff_right₀ mp).mp
    linarith only [bad,ineq]
  have rp : 0 ≤ r := div_nonneg (by linarith) ha.le
  have pos : 0 ≤ (N-A)*(m+r) + B := by
    linarith only [mul_le_mul_of_nonneg_right hd (add_nonneg hm rp),hb,cap,le]
  have hi : N*r^2 ≤ 32 := by
    linarith only [ineq,mul_nonneg (sub_nonneg.mpr le) pos,
      congrArg (fun t : ℚ => t*r) eq]
  have lo := mul_le_mul_of_nonneg_right hi (sq_nonneg A)
  rw [mul_assoc,← mul_pow,eq] at lo
  exact (not_lt_of_ge lo) test

set_option maxHeartbeats 4000000 in
theorem strict_pairs (h : Trifferent C) (hn : 18 ≤ n) : (n:ℚ)*density C^2 < 32 := by
  by_cases big : 29 ≤ n
  · exact strict_signed h big
  have cert : 0 < 16 + pairAlpha n ∧ 24 ≤ 32 - pairBeta n ∧
      -4 ≤ (n:ℚ)-(16 + pairAlpha n) ∧
      32*(16 + pairAlpha n)^2 < (n:ℚ)*(32 - pairBeta n)^2 := by
    interval_cases n <;> decide +kernel
  obtain ⟨a,b,c,d⟩ := cert
  exact cross _ _ _ _ a b c d (density_bounds h).1 (density_bounds h).2
    (by linarith only [finite_pairs h,defect_nonneg C])

end Contact399

namespace Trifference
theorem four_sqrt_two_18 (n : ℕ) (hn : 18 ≤ n) (C : Finset (Fin n → Fin 3))
    (h : ∀ x ∈ C, ∀ y ∈ C, ∀ z ∈ C, x ≠ y → x ≠ z → y ≠ z →
      ∃ i, x i ≠ y i ∧ x i ≠ z i ∧ y i ≠ z i) :
    Real.sqrt n * (C.card * (2/3:ℝ)^n) < 4 * Real.sqrt 2 := by

  have q := Contact399.strict_pairs (C := C) h hn
  unfold Contact399.density at q
  have qr := (Rat.cast_lt (K := ℝ)).mpr q
  push_cast at qr
  by_contra! bad
  have b := pow_le_pow_left₀ (mul_nonneg (by norm_num : (0:ℝ) ≤ 4) (Real.sqrt_nonneg _)) bad 2
  rw [mul_pow, mul_pow, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2),
    Real.sq_sqrt (Nat.cast_nonneg n)] at b
  linarith only [b,qr]

end Trifference
