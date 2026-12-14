module

public import FiniteBound
public import Mathlib.Analysis.Real.Sqrt

@[expose] public section


/-! Sum the projection errors with their actual subset sizes. -/
set_option autoImplicit false
namespace Contact399
open Finset
open scoped Classical
variable {n : ℕ} {C : Finset (W n)}

theorem first5 (s : Finset (Fin n)) :
    (∑ I ∈ s.powerset, (I.card : ℚ) * (5/9:ℚ)^I.card) =
      (s.card : ℚ) * (5/14) * (14/9:ℚ)^s.card := by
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
        (((insert i I : Finset _).card : ℚ) * (5/9:ℚ)^(insert i I : Finset _).card) =
        ((I.card : ℚ) * (5/9:ℚ)^I.card + (5/9:ℚ)^I.card) * (5/9) := by
      rw [card_insert_of_notMem (ne I m),pow_succ,Nat.cast_add,Nat.cast_one]
      ring
    rw [sum_congr rfl eq,← sum_mul,sum_add_distrib,ih,series,pow_succ,Nat.cast_add,Nat.cast_one]
    norm_num
    ring


theorem first3 (s : Finset (Fin n)) :
    (∑ I ∈ s.powerset, (I.card : ℚ) * (3/5:ℚ)^I.card) =
      (s.card : ℚ) * (3/8) * (8/5:ℚ)^s.card := by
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
        (((insert i I : Finset _).card : ℚ) * (3/5:ℚ)^(insert i I : Finset _).card) =
        ((I.card : ℚ) * (3/5:ℚ)^I.card + (3/5:ℚ)^I.card) * (3/5) := by
      rw [card_insert_of_notMem (ne I m),pow_succ,Nat.cast_add,Nat.cast_one]
      ring
    rw [sum_congr rfl eq,← sum_mul,sum_add_distrib,ih,series,pow_succ,Nat.cast_add,Nat.cast_one]
    norm_num
    ring


theorem weighted_size {m b x u v : ℚ} {k n : ℕ} (kn : k ≤ n)
    (hx : 0 ≤ x) (hm : b ≤ x + m) (cap : x ≤ m^2) (hb : 0 ≤ b)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (he : u * v = b * m) :
    ((k : ℚ) - 4) * b ≤ ((k : ℚ) - 4) * x + n / 2 * (u + v) +
      512 * m^2 * (1/8:ℚ)^k := by
  have hn : (0:ℚ) ≤ n := Nat.cast_nonneg _
  by_cases h : 4 ≤ k
  · have h1 : (4:ℚ) ≤ k := by exact_mod_cast h
    have h2 : (k:ℚ) ≤ n := by exact_mod_cast kn
    have ht := mul_le_mul_of_nonneg_left (tilt hx hm hu hv he) (sub_nonneg.mpr h1)
    have ha := mul_le_mul_of_nonneg_right (show (k:ℚ)-4 ≤ n by linarith) (add_nonneg hu hv)
    have hc := mul_nonneg (sq_nonneg m) (pow_nonneg (by norm_num : (0:ℚ) ≤ 1/8) k)
    linarith
  · have pos := mul_nonneg hn (add_nonneg hu hv)
    interval_cases k <;> norm_num <;> linarith [sq_nonneg m]

theorem cost_size (C : Finset (W n)) (I : Finset (Fin n)) :
    ((I.card : ℚ) - 4) * ((C.card : ℚ)^2 * (1/3:ℚ)^I.card) ≤
    ((I.card : ℚ) - 4) * coll C I +
    (I.card : ℚ) / 2 * (U C.card n I.card + V C.card n I.card) +
    512 * (C.card : ℚ)^2 * (1/8:ℚ)^I.card := by
  have range := coll_range C I
  refine weighted_size le_rfl range.1 (projection C I) range.2 ?_ ?_ ?_ ?_
  · exact mul_nonneg (sq_nonneg _) (pow_nonneg (by norm_num) _)
  · exact mul_nonneg (mul_nonneg (sq_nonneg _) (pow_nonneg (by norm_num) _)) (pow_nonneg (by norm_num) _)
  · exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (by norm_num) _)) (pow_nonneg (by norm_num) _)
  · unfold U V
    calc
      _ = (C.card : ℚ)^3 * ((24/29:ℚ)^n * (29/24:ℚ)^n) *
            ((5/9:ℚ)^I.card * (3/5:ℚ)^I.card) := by ring
      _ = _ := by rw [← mul_pow,← mul_pow]; norm_num; ring

theorem lower_size (C : Finset (W n)) :
    ((n : ℚ) / 4 - 4) * (C.card : ℚ)^2 * (4/3:ℚ)^n ≤
      (∑ I, ((I.card : ℚ) - 4) * coll C I) +
      (n : ℚ) / 2 * (5/14 * (C.card : ℚ)^2 * (24/29:ℚ)^n * (14/9:ℚ)^n +
        3/8 * C.card * (29/24:ℚ)^n * (8/5:ℚ)^n) +
      512 * (C.card : ℚ)^2 * (9/8:ℚ)^n := by
  have he := sum_le_sum (s := univ) fun I _ => cost_size C I
  have s (z : ℚ) : (∑ I : Finset (Fin n), z^I.card) = (1 + z)^n := by
    simpa using series (univ : Finset (Fin n)) z
  have f : (∑ I : Finset (Fin n), (I.card : ℚ) * (1/3:ℚ)^I.card) =
      (n : ℚ) / 4 * (4/3:ℚ)^n := by simpa using first (univ : Finset (Fin n))
  have lhs (I : Finset (Fin n)) :
      ((I.card : ℚ) - 4) * ((C.card : ℚ)^2 * (1/3:ℚ)^I.card) =
      (C.card : ℚ)^2 * ((I.card : ℚ) * (1/3:ℚ)^I.card) -
      4 * (C.card : ℚ)^2 * (1/3:ℚ)^I.card := by ring
  rw [sum_congr rfl (fun I _ => lhs I),sum_sub_distrib,← mul_sum,← mul_sum,f,s] at he

  have e (I : Finset (Fin n)) :
      (I.card : ℚ) / 2 * (U C.card n I.card + V C.card n I.card) =
      ((C.card : ℚ)^2 * (24/29:ℚ)^n / 2) * ((I.card : ℚ) * (5/9:ℚ)^I.card) +
      ((C.card : ℚ) * (29/24:ℚ)^n / 2) * ((I.card : ℚ) * (3/5:ℚ)^I.card) := by
    unfold U V
    ring
  have f5 := first5 (univ : Finset (Fin n))
  have f3 := first3 (univ : Finset (Fin n))
  simp only [powerset_univ,card_univ,Fintype.card_fin] at f5 f3
  simp only [e,sum_add_distrib,← mul_sum,s,f5,f3] at he
  norm_num at he ⊢
  linarith only [he]

theorem finite_size (h : Trifferent C) :
    ((n : ℚ) - 16) * density C ^ 2 + 32 * density C + defect C ≤
      32 + 2 * n * (5/14 * (28/29:ℚ)^n * density C ^ 2 + 3/8 * (29/30:ℚ)^n * density C) +
      2048 * (27/32:ℚ)^n * density C ^ 2 := by
  have dh : defect C * (2 * 3^n) = (deviation C : ℚ) := by
    exact div_mul_cancel₀ _ (ne_of_gt (mul_pos (by norm_num) (pow_pos (by norm_num) _)))
  have low := lower_size C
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
  have g3 := g (27/32)
  have g4 := congrArg (fun x : ℚ => (29/30:ℚ)^n * x) f
  have t : (29/30:ℚ)^n * ((C.card : ℚ) * 2^n) =
      C.card * (29/24:ℚ)^n * (8/5:ℚ)^n := by
    rw [mul_left_comm,mul_assoc (C.card : ℚ),← mul_pow,← mul_pow]
    norm_num
  change (29/30:ℚ)^n * (3^n * density C) = _ at g4
  rw [t] at g4
  norm_num at g1 g2 g3
  have eq : (24/29:ℚ)^n * (14/9:ℚ)^n = (112/87:ℚ)^n := by rw [← mul_pow]; norm_num
  rw [mul_assoc (5/14 * (C.card : ℚ)^2),eq] at low
  apply (mul_le_mul_iff_right₀ (pow_pos (by norm_num : (0:ℚ) < 3) n)).mp
  linarith only [low,high,dh,f,g1,g2,g3,congrArg (fun x : ℚ => n*x) g1,
    congrArg (fun x : ℚ => n*x) g2,congrArg (fun x : ℚ => n*x) g4]

theorem threshold_coefficients (n : ℕ) (hn : 39 ≤ n) :
    5/14 * (2 * (n:ℚ) * (28/29:ℚ)^n) + 2048 * (27/32:ℚ)^n ≤ 10 ∧
    3/8 * (2 * (n:ℚ) * (29/30:ℚ)^n) ≤ 8 := by
  induction n, hn using Nat.le_induction with
  | base => decide +kernel
  | succ n hn ih =>
    have big : (39:ℚ) ≤ n := by exact_mod_cast hn
    have step (r : ℚ) (hr : 0 ≤ r) (hl : r ≤ 29/30) :
        2 * (n + 1 : ℚ) * r^(n+1) ≤ 2 * (n:ℚ) * r^n := by
      rw [pow_succ]
      have he : ((n:ℚ) + 1) * r ≤ n := by
        linarith [mul_le_mul_of_nonneg_left hl (show (0:ℚ) ≤ n + 1 by linarith)]
      nlinarith only [mul_le_mul_of_nonneg_right he (pow_nonneg hr n)]
    have he : (27/32:ℚ)^(n+1) ≤ (27/32:ℚ)^n := by
      rw [pow_succ]
      nlinarith only [pow_nonneg (by norm_num : (0:ℚ) ≤ 27/32) n]
    rw [Nat.cast_add,Nat.cast_one]
    constructor
    · linarith only [step (28/29) (by norm_num) (by norm_num),he,ih.1]
    · linarith only [step (29/30) (by norm_num) le_rfl,ih.2]

theorem leading_algebra (n m : ℚ) (hn : 39 ≤ n) (hm : 0 ≤ m)
    (hq : (n - 26) * m^2 + 24*m ≤ 32) : n*m^2 < 32 := by
  by_contra! bad
  have mp : 0 < m := by
    by_contra! h
    have z : m = 0 := le_antisymm h hm
    norm_num [z] at bad
  have h1 : (24:ℚ) * m ≤ 26*m^2 := by linarith only [hq,bad]
  have h2 : (24:ℚ) ≤ 26*m := by
    apply (mul_le_mul_iff_right₀ mp).mp
    nlinarith only [h1]
  have h3 : (12/13:ℚ) ≤ m := by linarith
  have h4 : (12/13:ℚ)^2 ≤ m^2 :=
    pow_le_pow_left₀ (by norm_num) h3 2
  have a1 := mul_le_mul (show (39 - 26:ℚ) ≤ n-26 by linarith)
    h4 (sq_nonneg (12/13:ℚ)) (show 0 ≤ n-26 by linarith)
  have b1 := mul_le_mul_of_nonneg_left h3 (show (0:ℚ) ≤ 24 by norm_num)
  linarith only [hq,a1,b1]


theorem strict_size (h : Trifferent C) (hn : 39 ≤ n) : (n:ℚ)*density C^2 < 32 := by
  obtain ⟨ha,hb⟩ := threshold_coefficients n hn
  have hm := (density_bounds h).1
  apply leading_algebra _ _ (by exact_mod_cast hn) hm
  linarith only [finite_size h,defect_nonneg C,
    mul_le_mul_of_nonneg_right ha (sq_nonneg (density C)),
    mul_le_mul_of_nonneg_right hb hm]

end Contact399

namespace Trifference
theorem four_sqrt_two_39 (n : ℕ) (hn : 39 ≤ n) (C : Finset (Fin n → Fin 3))
    (h : ∀ x ∈ C, ∀ y ∈ C, ∀ z ∈ C, x ≠ y → x ≠ z → y ≠ z →
      ∃ i, x i ≠ y i ∧ x i ≠ z i ∧ y i ≠ z i) :
    Real.sqrt n * (C.card * (2/3:ℝ)^n) < 4 * Real.sqrt 2 := by

  have q := Contact399.strict_size (C := C) h hn
  unfold Contact399.density at q
  have qr := (Rat.cast_lt (K := ℝ)).mpr q
  push_cast at qr
  by_contra! bad
  have b := pow_le_pow_left₀ (mul_nonneg (by norm_num : (0:ℝ) ≤ 4) (Real.sqrt_nonneg _)) bad 2
  rw [mul_pow, mul_pow, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2),
    Real.sq_sqrt (Nat.cast_nonneg n)] at b
  linarith only [b,qr]

end Trifference

namespace Contact399

theorem cubic_budget (n : ℕ) (hn : 200 ≤ n) :
    (n:ℚ)^3 * (29/30:ℚ)^n ≤ 9500 ∧
    2048 * (n:ℚ)^2 * (27/32:ℚ)^n ≤ 1 := by
  induction n, hn using Nat.le_induction with
  | base => decide +kernel
  | succ n hn ih =>
    have big : (200:ℚ) ≤ n := by exact_mod_cast hn
    have step : (n:ℚ) + 1 ≤ 201/200 * n := by linarith
    have go (k : ℕ) (r : ℚ) (hr : 0 ≤ r) (hc : (201/200:ℚ)^k * r ≤ 1) :
        ((n:ℚ)+1)^k * r^(n+1) ≤ (n:ℚ)^k * r^n := by
      rw [pow_succ r]
      have a := pow_le_pow_left₀ (show (0:ℚ) ≤ n + 1 by linarith) step k
      rw [mul_pow] at a
      have b := mul_le_mul_of_nonneg_right a (mul_nonneg (pow_nonneg hr n) hr)
      have c := mul_le_mul_of_nonneg_right hc
        (mul_nonneg (pow_nonneg (Nat.cast_nonneg (α := ℚ) n) k) (pow_nonneg hr n))
      linarith only [b,c]
    rw [Nat.cast_add,Nat.cast_one]
    constructor
    · exact (go 3 (29/30) (by norm_num) (by norm_num)).trans ih.1
    · linarith only [go 2 (27/32) (by norm_num) (by norm_num),ih.2]

-- The constant 32 * 12^2 absorbs all three projection errors.
theorem remainder200 {n : ℕ} {C : Finset (W n)} (h : Trifferent C) (hn : 200 ≤ n) :
    (n:ℚ) * (n * density C + 16)^2 < 32 * ((n:ℚ)+12)^2 := by
  have big : (200:ℚ) ≤ n := by exact_mod_cast hn
  have lead := strict_size h (by omega)
  have sq := sq_nonneg (density C)
  have small : density C ^ 2 ≤ 4/25 := by
    linarith only [lead,mul_le_mul_of_nonneg_right big sq]
  have lin : density C ≤ 2/5 := by
    linarith only [small,sq_nonneg (density C - 2/5)]
  obtain ⟨a,b⟩ := cubic_budget n hn
  have a' : (n:ℚ)^3 * (28/29:ℚ)^n ≤ 9500 :=
    le_trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by norm_num) (by norm_num : (28/29:ℚ) ≤ 29/30) n)
      (pow_nonneg (Nat.cast_nonneg n) 3)) a
  have cost := mul_le_mul_of_nonneg_left (finite_size h) (sq_nonneg (n:ℚ))
  linarith only [cost, mul_nonneg (sq_nonneg (n:ℚ)) (defect_nonneg C),
    mul_le_mul_of_nonneg_right a' sq, mul_le_mul_of_nonneg_right a (density_bounds h).1,
    mul_le_mul_of_nonneg_right b sq, small, lin,
    mul_le_mul_of_nonneg_left lead.le (Nat.cast_nonneg (α := ℚ) n)]

end Contact399

namespace Trifference

theorem explicit_bound_200 (n : ℕ) (hn : 200 ≤ n) (C : Finset (Fin n → Fin 3))
    (h : ∀ x ∈ C, ∀ y ∈ C, ∀ z ∈ C, x ≠ y → x ≠ z → y ≠ z →
      ∃ i, x i ≠ y i ∧ x i ≠ z i ∧ y i ≠ z i) :
    Real.sqrt n * ((n : ℝ) * (C.card * (2/3:ℝ)^n) + 16) <
      4 * Real.sqrt 2 * ((n : ℝ) + 12) := by
  have q := Contact399.remainder200 (C := C) h hn
  unfold Contact399.density at q
  have qr := (Rat.cast_lt (K := ℝ)).mpr q
  push_cast at qr
  by_contra! bad
  have pos := mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 4) (Real.sqrt_nonneg 2))
    (show (0:ℝ) ≤ n + 12 by exact add_nonneg (Nat.cast_nonneg n) (by norm_num))
  have b := pow_le_pow_left₀ pos bad 2
  rw [mul_pow, mul_pow 4, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2),
    mul_pow (Real.sqrt n), Real.sq_sqrt (Nat.cast_nonneg n)] at b
  linarith only [b,qr]

end Trifference
