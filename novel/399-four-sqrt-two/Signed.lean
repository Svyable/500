module

public import SizeMoment

@[expose] public section

/-! Count the entire negative part of the signed moment by finite differences. -/
set_option autoImplicit false
namespace Contact399
open Finset
open scoped Classical
variable {n : ℕ} {C : Finset (W n)}

def loss (d k : ℕ) : ℚ := ((d - k : ℕ) : ℚ)

def mass (x : ℚ) : ℚ := 4 + 3*x + x*(x-1) + x*(x-1)*(x-2)/6

theorem count_loss (s : Finset (Fin n)) :
    (∑ I ∈ s.powerset, loss 4 I.card) = mass s.card := by
  suffices aux : (∑ I ∈ s.powerset, loss 4 I.card) = mass s.card ∧
      (∑ I ∈ s.powerset, loss 3 I.card) = 3 + 2*(s.card : ℚ) + s.card*((s.card : ℚ)-1)/2 ∧
      (∑ I ∈ s.powerset, loss 2 I.card) = 2 + (s.card : ℚ) ∧
      (∑ I ∈ s.powerset, loss 1 I.card) = 1 from aux.1
  induction s using Finset.induction_on with
  | empty => norm_num [loss, mass]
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
    have step (d : ℕ) :
        (∑ I ∈ (insert i s : Finset _).powerset, loss (d+1) I.card) =
          (∑ I ∈ s.powerset, loss (d+1) I.card) + ∑ I ∈ s.powerset, loss d I.card := by
      rw [powerset_insert,sum_union disj,sum_image inj]
      refine congrArg ((∑ I ∈ s.powerset, loss (d+1) I.card) + ·) ?_
      apply sum_congr rfl
      intro I m
      rw [card_insert_of_notMem (ne I m)]
      simp [loss]
    obtain ⟨a,b,c,d⟩ := ih
    have z : (∑ I ∈ s.powerset, loss 0 I.card) = 0 := by simp [loss]
    have s4 := step 3
    have s3 := step 2
    have s2 := step 1
    have s1 := step 0
    norm_num at s4 s3 s2 s1
    rw [s4,s3,s2,s1,a,b,c,d,z,card_insert_of_notMem hi,Nat.cast_add,Nat.cast_one]
    unfold mass
    exact ⟨by ring,by ring,by ring,by ring⟩

theorem signed_cost (C : Finset (W n)) (I : Finset (Fin n)) :
    ((I.card : ℚ) - 4) * ((C.card : ℚ)^2 * (1/3:ℚ)^I.card) ≤
    ((I.card : ℚ) - 4) * coll C I +
    (((I.card : ℚ) - 4) / 2 * U C.card n I.card +
     ((I.card : ℚ) - 4) / 2 * V C.card n I.card) +
    ((C.card : ℚ)^2 + ((C.card : ℚ)^2 * (24/29:ℚ)^n + C.card * (29/24:ℚ)^n)/2) *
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
      mul_le_mul_of_nonneg_left (coll_range C I).2 q,mul_nonneg q b]

set_option maxHeartbeats 1200000 in
theorem lower_signed (C : Finset (W n)) :
    ((n : ℚ) / 4 - 4) * (C.card : ℚ)^2 * (4/3:ℚ)^n ≤
      (∑ I, ((I.card : ℚ) - 4) * coll C I) +
      ((n * (5/14:ℚ) - 4)/2 * (C.card : ℚ)^2 * (24/29:ℚ)^n * (14/9:ℚ)^n +
        (n * (3/8:ℚ) - 4)/2 * C.card * (29/24:ℚ)^n * (8/5:ℚ)^n) +
      ((C.card : ℚ)^2 + ((C.card : ℚ)^2 * (24/29:ℚ)^n + C.card * (29/24:ℚ)^n)/2) *
        mass n := by
  have he := sum_le_sum (s := univ) fun I _ => signed_cost C I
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
  linarith only [he]

def alpha (n : ℕ) : ℚ :=
  2 * (n * (5/14:ℚ) - 4) * (28/29:ℚ)^n +
    (4 * (3/4:ℚ)^n + 2 * (18/29:ℚ)^n) * mass n

def beta (n : ℕ) : ℚ :=
  2 * (n * (3/8:ℚ) - 4) * (29/30:ℚ)^n + 2 * (29/48:ℚ)^n * mass n

set_option maxHeartbeats 2400000 in
theorem finite_signed (h : Trifferent C) :
    ((n : ℚ) - 16) * density C ^ 2 + 32 * density C + defect C ≤
      32 + alpha n * density C ^ 2 + beta n * density C := by
  have dh : defect C * (2 * 3^n) = (deviation C : ℚ) := by
    exact div_mul_cancel₀ _ (ne_of_gt (mul_pos (by norm_num) (pow_pos (by norm_num) _)))
  have low := lower_signed C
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
  unfold alpha beta
  apply (mul_le_mul_iff_right₀ (pow_pos (by norm_num : (0:ℚ) < 3) n)).mp
  linarith only [low,high,dh,f,g1,g2,g4,
    congrArg (fun x : ℚ => n*x) g1,congrArg (fun x : ℚ => n*x) g2,
    congrArg (fun x : ℚ => n*x) g4,congrArg (fun x : ℚ => mass n*x) g3,
    congrArg (fun x : ℚ => mass n*x) g5,congrArg (fun x : ℚ => mass n*x) g6]

set_option maxHeartbeats 2000000 in
theorem strict_signed (h : Trifferent C) (hn : 29 ≤ n) : (n:ℚ)*density C^2 < 32 := by
  by_cases big : 39 ≤ n
  · exact strict_size h big
  have coef : alpha n ≤ 9 ∧ beta n ≤ 57/10 := by
    interval_cases n <;> decide +kernel
  have hm := (density_bounds h).1
  have hq : ((n:ℚ) - 25) * density C ^ 2 + 263/10 * density C ≤ 32 := by
    linarith only [finite_signed h,defect_nonneg C,
      mul_le_mul_of_nonneg_right coef.1 (sq_nonneg (density C)),
      mul_le_mul_of_nonneg_right coef.2 hm]
  have hn' : (29:ℚ) ≤ n := by exact_mod_cast hn
  suffices alg : ∀ m : ℚ, 0 ≤ m → ((n:ℚ)-25)*m^2 + 263/10*m ≤ 32 → (n:ℚ)*m^2 < 32 from
    alg _ hm hq
  intro m hm' hq'
  clear hm hq hn
  by_contra! bad
  have mp : 0 < m := by
    by_contra! h
    have z : m = 0 := le_antisymm h hm'
    norm_num [z] at bad
  have h1 : (253/10:ℚ) * m ≤ 25*m^2 := by linarith only [hq',bad]
  have h2 : (253/10:ℚ) ≤ 25*m := by
    apply (mul_le_mul_iff_right₀ mp).mp
    nlinarith only [h1]
  have h3 : (263/250:ℚ) ≤ m := by linarith
  have h4 : (263/250:ℚ)^2 ≤ m^2 :=
    pow_le_pow_left₀ (by norm_num) h3 2
  have a1 := mul_le_mul (show (29 - 25:ℚ) ≤ n-25 by linarith)
    h4 (sq_nonneg (263/250:ℚ)) (show 0 ≤ n-25 by linarith)
  have b1 := mul_le_mul_of_nonneg_left h3 (show (0:ℚ) ≤ 24 by norm_num)
  linarith only [hq',a1,b1]


end Contact399

namespace Trifference
theorem four_sqrt_two_29 (n : ℕ) (hn : 29 ≤ n) (C : Finset (Fin n → Fin 3))
    (h : ∀ x ∈ C, ∀ y ∈ C, ∀ z ∈ C, x ≠ y → x ≠ z → y ≠ z →
      ∃ i, x i ≠ y i ∧ x i ≠ z i ∧ y i ≠ z i) :
    Real.sqrt n * (C.card * (2/3:ℝ)^n) < 4 * Real.sqrt 2 := by

  have q := Contact399.strict_signed (C := C) h hn
  unfold Contact399.density at q
  have qr := (Rat.cast_lt (K := ℝ)).mpr q
  push_cast at qr
  by_contra! bad
  have b := pow_le_pow_left₀ (mul_nonneg (by norm_num : (0:ℝ) ≤ 4) (Real.sqrt_nonneg _)) bad 2
  rw [mul_pow, mul_pow, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2),
    Real.sq_sqrt (Nat.cast_nonneg n)] at b
  linarith only [b,qr]

end Trifference
