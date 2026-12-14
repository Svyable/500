import SizeMoment

/-! Keep the signed weight k - 4 in both geometric errors. -/
set_option autoImplicit false
set_option maxHeartbeats 3000000
namespace Contact399
open Finset
open scoped Classical
variable {n : ℕ} {C : Finset (W n)}

lemma small_tilts (hn : 29 ≤ n) (hd : 1/2 ≤ density C) (k : ℕ) :
    U C.card n k + V C.card n k ≤ (C.card : ℚ)^2 / 15 := by
  have a : (24/29:ℚ)^n ≤ 1/30 :=
    (pow_le_pow_of_le_one (by norm_num : (0:ℚ) ≤ 24/29) (by norm_num) hn).trans (by decide +kernel)
  have b : (29/36:ℚ)^n ≤ 1/60 :=
    (pow_le_pow_of_le_one (by norm_num : (0:ℚ) ≤ 29/36) (by norm_num) hn).trans (by decide +kernel)
  have v : (29/24:ℚ)^n ≤ (C.card : ℚ) / 30 := by
    apply (mul_le_mul_iff_left₀ (pow_pos (by norm_num : (0:ℚ) < 2/3) n)).mp
    rw [← mul_pow,show (29/24:ℚ)*(2/3) = 29/36 by norm_num]
    unfold density at hd
    linarith
  have f := mul_le_mul_of_nonneg_left
    (mul_le_mul a (show (5/9:ℚ)^k ≤ 1 from pow_le_one₀ (by norm_num) (by norm_num))
      (pow_nonneg (by norm_num) _) (by norm_num)) (sq_nonneg (C.card : ℚ))
  have g := mul_le_mul_of_nonneg_left
    (mul_le_mul v (show (3/5:ℚ)^k ≤ 1 from pow_le_one₀ (by norm_num) (by norm_num))
      (pow_nonneg (by norm_num) _) (div_nonneg (Nat.cast_nonneg _) (by norm_num))) (Nat.cast_nonneg (α := ℚ) C.card)
  unfold U V
  linarith only [f,g]

def fee (k : ℕ) : ℚ :=
  (if k = 0 then 4 else 0) + (if k = 1 then 3 else 0) +
  (if k = 2 then 2 else 0) + (if k = 3 then 1 else 0)

lemma fee_nonneg (k : ℕ) : 0 ≤ fee k := by
  by_cases h : 4 ≤ k
  · simp [fee, show k ≠ 0 by omega, show k ≠ 1 by omega, show k ≠ 2 by omega, show k ≠ 3 by omega]
  interval_cases k <;> norm_num [fee]

def total (n : ℕ) : ℚ :=
  (n.choose 0 : ℚ) * 4 + (n.choose 1 : ℚ) * 3 + (n.choose 2 : ℚ) * 2 + (n.choose 3 : ℚ) * 1

lemma fee_sum : (∑ I : Finset (Fin n), fee I.card) = total n := by
  have layer (k : ℕ) (a : ℚ) :
      (∑ I : Finset (Fin n), if I.card = k then a else 0) = (n.choose k : ℚ) * a := by
    have eq : (univ.filter (fun I : Finset (Fin n) => I.card = k)) = powersetCard k univ := by
      ext I
      simp [mem_powersetCard]
    rw [← sum_filter,eq,sum_const,card_powersetCard,card_univ,Fintype.card_fin,nsmul_eq_mul]
  simp only [fee,sum_add_distrib,layer,total]

theorem signed_cost (hn : 29 ≤ n) (hd : 1/2 ≤ density C) (I : Finset (Fin n)) :
    ((I.card : ℚ) - 4) * ((C.card : ℚ)^2 * (1/3:ℚ)^I.card) ≤
    ((I.card : ℚ) - 4) * coll C I +
    ((I.card : ℚ) - 4) / 2 * (U C.card n I.card + V C.card n I.card) +
    (C.card : ℚ)^2 * fee I.card := by
  have range := coll_range C I
  have ht : 2 * ((C.card : ℚ)^2 * (1/3:ℚ)^I.card - coll C I) ≤ U C.card n I.card + V C.card n I.card := by
    refine tilt range.1 (projection C I) ?_ ?_ ?_
    · exact mul_nonneg (mul_nonneg (sq_nonneg _) (pow_nonneg (by norm_num) _)) (pow_nonneg (by norm_num) _)
    · exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (by norm_num) _)) (pow_nonneg (by norm_num) _)
    · unfold U V
      calc
        _ = (C.card : ℚ)^3 * ((24/29:ℚ)^n * (29/24:ℚ)^n) *
              ((5/9:ℚ)^I.card * (3/5:ℚ)^I.card) := by ring
        _ = _ := by rw [← mul_pow,← mul_pow]; norm_num; ring
  by_cases h : 4 ≤ I.card
  · have h1 : (4:ℚ) ≤ I.card := by exact_mod_cast h
    have hc := mul_nonneg (sq_nonneg (C.card : ℚ)) (fee_nonneg I.card)
    linarith only [mul_le_mul_of_nonneg_left ht (sub_nonneg.mpr h1),hc]
  have z := small_tilts hn hd I.card
  have cap := range.2
  generalize I.card = k at h z ⊢
  interval_cases k <;> norm_num [fee] at z ⊢ <;> linarith only [cap,z,sq_nonneg (C.card : ℚ)]

theorem lower_signed (hn : 29 ≤ n) (hd : 1/2 ≤ density C) :
    ((n : ℚ) / 4 - 4) * (C.card : ℚ)^2 * (4/3:ℚ)^n ≤
      (∑ I, ((I.card : ℚ) - 4) * coll C I) +
      1/2 * ((n * (5/14:ℚ) - 4) * (C.card : ℚ)^2 * (24/29:ℚ)^n * (14/9:ℚ)^n +
        (n * (3/8:ℚ) - 4) * C.card * (29/24:ℚ)^n * (8/5:ℚ)^n) +
      (C.card : ℚ)^2 * total n := by
  have he := sum_le_sum (s := univ) fun I _ => signed_cost hn hd I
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
      ((I.card : ℚ) - 4) / 2 * (U C.card n I.card + V C.card n I.card) =
      ((C.card : ℚ)^2 * (24/29:ℚ)^n / 2) * ((I.card : ℚ) * (5/9:ℚ)^I.card) +
      ((C.card : ℚ) * (29/24:ℚ)^n / 2) * ((I.card : ℚ) * (3/5:ℚ)^I.card) -
      2 * (C.card : ℚ)^2 * (24/29:ℚ)^n * (5/9:ℚ)^I.card -
      2 * (C.card : ℚ) * (29/24:ℚ)^n * (3/5:ℚ)^I.card := by
    unfold U V
    ring
  have f5 := first5 (univ : Finset (Fin n))
  have f3 := first3 (univ : Finset (Fin n))
  simp only [powerset_univ,card_univ,Fintype.card_fin] at f5 f3
  simp only [e,sum_sub_distrib,sum_add_distrib,← mul_sum,fee_sum,s,f5,f3] at he
  norm_num at he ⊢
  linarith only [he]

theorem finite_signed (h : Trifferent C) (hn : 29 ≤ n) (hd : 1/2 ≤ density C) :
    ((n : ℚ) - 16) * density C ^ 2 + 32 * density C + defect C ≤
      32 + 2 * ((n * (5/14:ℚ) - 4) * (28/29:ℚ)^n * density C ^ 2 + (n * (3/8:ℚ) - 4) * (29/30:ℚ)^n * density C) +
      4 * total n * (3/4:ℚ)^n * density C ^ 2 := by
  have dh : defect C * (2 * 3^n) = (deviation C : ℚ) := by
    exact div_mul_cancel₀ _ (ne_of_gt (mul_pos (by norm_num) (pow_pos (by norm_num) _)))
  have low := lower_signed hn hd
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
  have g4 := congrArg (fun x : ℚ => (29/30:ℚ)^n * x) f
  have t : (29/30:ℚ)^n * ((C.card : ℚ) * 2^n) =
      C.card * (29/24:ℚ)^n * (8/5:ℚ)^n := by
    rw [mul_left_comm,mul_assoc (C.card : ℚ),← mul_pow,← mul_pow]
    norm_num
  change (29/30:ℚ)^n * (3^n * density C) = _ at g4
  rw [t] at g4
  norm_num at g1 g2 g3
  have eq : (24/29:ℚ)^n * (14/9:ℚ)^n = (112/87:ℚ)^n := by rw [← mul_pow]; norm_num
  rw [mul_assoc ((n * (5/14:ℚ) - 4) * (C.card : ℚ)^2),eq] at low
  apply (mul_le_mul_iff_right₀ (pow_pos (by norm_num : (0:ℚ) < 3) n)).mp
  linarith only [low,high,dh,f,g1,g2,g4,congrArg (fun x : ℚ => total n*x) g3,congrArg (fun x : ℚ => n*x) g1,
    congrArg (fun x : ℚ => n*x) g2,congrArg (fun x : ℚ => n*x) g4]

theorem signed_coeff (n : ℕ) (hn : 29 ≤ n) (hu : n ≤ 38) :
    2 * (n * (5/14:ℚ) - 4) * (28/29:ℚ)^n + 4 * total n * (3/4:ℚ)^n ≤ 9 ∧
    2 * (n * (3/8:ℚ) - 4) * (29/30:ℚ)^n ≤ 567/100 := by
  interval_cases n <;> decide +kernel

theorem strict_signed (h : Trifferent C) (hn : 29 ≤ n) : (n:ℚ)*density C^2 < 32 := by
  by_cases hl : 39 ≤ n
  · exact strict_size h hl
  have hu : n ≤ 38 := by omega
  have lo : (29:ℚ) ≤ n := by exact_mod_cast hn
  have hi : (n:ℚ) ≤ 38 := by exact_mod_cast hu
  have hm := (density_bounds h).1
  by_contra! bad
  have hd : 1/2 ≤ density C := by
    by_contra! tiny
    nlinarith only [bad,mul_le_mul hi (pow_le_pow_left₀ hm tiny.le 2)
      (sq_nonneg _) (by norm_num)]
  obtain ⟨ha,hb⟩ := signed_coeff n hn hu
  have q : ((n:ℚ)-25)*density C^2 + 2633/100*density C ≤ 32 := by
    linarith only [finite_signed h hn hd,defect_nonneg C,
      mul_le_mul_of_nonneg_right ha (sq_nonneg (density C)),mul_le_mul_of_nonneg_right hb hm]
  have big : 2633/2500 ≤ density C := by
    apply (mul_le_mul_iff_right₀ (show 0 < density C by linarith)).mp
    nlinarith only [q,bad]
  have step := mul_le_mul (show (29-25:ℚ) ≤ n-25 by linarith)
    (pow_le_pow_left₀ (by norm_num) big 2) (sq_nonneg _) (by linarith)
  linarith only [step,big,q]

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

#print axioms Trifference.four_sqrt_two_29

/-! The contribution of an ordered pair agreeing in t coordinates is
(t/2 - 4) 2^t. Adding a multiple of occupancy caps its negative part. -/
namespace Contact399
open Finset
open scoped Classical
set_option maxHeartbeats 3000000
variable {n : ℕ} {C : Finset (W n)}

lemma half_subsets (s : Finset (Fin n)) :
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
        ((insert i I).card : ℚ) = I.card + (1:ℚ) := by
      rw [card_insert_of_notMem (ne I m),Nat.cast_add,Nat.cast_one]
    rw [sum_congr rfl eq,sum_add_distrib,ih,sum_const,card_powerset,nsmul_eq_mul,
      Nat.cast_pow,Nat.cast_ofNat,pow_succ,Nat.cast_add,Nat.cast_one]
    ring

lemma box_budget (h : Trifferent C) : (∑ I, coll C I) ≤ C.card * (2:ℚ)^n := by
  have all : (∑ I, coll C I) = ∑ q, (((box C q).card : ℚ)^2 - (box C q).card) := by
    simpa only [true_and,ite_true,box] using
      exchange C Avoids (fun _ => True) (by simpa only [true_and] using (avoid_count (n := n)))
  rw [all,← incidence C]
  apply sum_le_sum
  intro q _
  have := box_size h q
  interval_cases (box C q).card <;> norm_num

def tiltRate (n : ℕ) : ℚ := if n ≤ 24 then 1 else 1/2
def loss (n : ℕ) : ℚ := if n ≤ 24 then 16 else 32

lemma pair_floor (n t : ℕ) :
    -loss n ≤ ((t:ℚ)/2 - 4 + tiltRate n)*2^t := by
  by_cases h : 8 ≤ t
  · have ht : (8:ℚ) ≤ t := by exact_mod_cast h
    apply le_trans (b := (0:ℚ))
    · unfold loss; split <;> norm_num
    · exact mul_nonneg (by unfold tiltRate; split <;> linarith) (by positivity)
  unfold loss tiltRate
  split <;> interval_cases t <;> norm_num

lemma single_pair (x y : W n) :
    -loss n ≤ ∑ I : Finset (Fin n), ((I.card:ℚ)-4+tiltRate n) *
        (if x ≠ y ∧ Agree I x y then (1:ℚ) else 0) := by
  by_cases h : x = y
  · simp [h]; unfold loss; split <;> norm_num
  let E := univ.filter fun i => x i = y i
  have f : (univ.filter fun I => Agree I x y) = E.powerset := by
    ext I; rw [mem_filter]
    simp [Agree,E,subset_iff]
  simp only [h, ne_eq, not_false_eq_true,true_and,mul_ite,mul_one,mul_zero]
  rw [← sum_filter,f,sum_add_distrib,sum_sub_distrib,half_subsets,sum_const,sum_const,
    card_powerset,nsmul_eq_mul,nsmul_eq_mul,Nat.cast_pow,Nat.cast_ofNat]
  linarith only [pair_floor n E.card]

lemma tilted_quadratic (h : Trifferent C) :
    (8 - tiltRate n)*2^n*C.card - loss n*(C.card:ℚ)^2 ≤ 8*3^n := by
  have low : (∑ _x ∈ C, ∑ _y ∈ C, -loss n) ≤
      ∑ I : Finset (Fin n), ((I.card:ℚ)-4+tiltRate n)*coll C I := by
    unfold coll
    simp only [mul_sum]
    rw [sum_comm (s := (univ : Finset (Finset (Fin n)))) (t := C)]
    apply sum_le_sum
    intro x _
    rw [sum_comm (s := (univ : Finset (Finset (Fin n)))) (t := C)]
    exact sum_le_sum fun y _ => single_pair x y
  simp only [sum_const,nsmul_eq_mul,add_mul,sum_add_distrib,← mul_sum] at low
  have hp : 0 ≤ tiltRate n := by unfold tiltRate; split <;> norm_num
  linarith only [low,signed_moment h,show (0:ℚ) ≤ deviation C by exact_mod_cast deviation_nonneg C,
    mul_le_mul_of_nonneg_left (box_budget h) hp]

def boundary : ℕ → ℕ
  | 9 => 73
  | 10 => 104
  | 11 => 148
  | 12 => 212
  | 13 => 306
  | 14 => 442
  | 15 => 640
  | 16 => 929
  | 17 => 1352
  | 18 => 1971
  | 19 => 2877
  | 20 => 4207
  | 21 => 6158
  | 22 => 9024
  | 23 => 13238
  | 24 => 19439
  | 25 => 28569
  | 26 => 42021
  | 27 => 61853
  | 28 => 91107
  | _ => 0

lemma checks (n : ℕ) (hl : 9 ≤ n) (hu : n ≤ 28) :
    (n:ℚ)*(((boundary n-1:ℕ):ℚ)*(2/3:ℚ)^n)^2 < 32 ∧
    8*3^n < (8-tiltRate n)*2^n*boundary n - loss n*(boundary n:ℚ)^2 ∧
    loss n * (2*(3/2:ℚ)^n + boundary n) ≤ (8-tiltRate n)*2^n := by
  interval_cases n <;> decide +kernel

theorem strict_below_29 (h : Trifferent C) (hu : n ≤ 28) : (n:ℚ)*density C^2 < 32 := by
  obtain ⟨hp,hm⟩ := density_bounds h
  by_cases hs : n ≤ 7
  · have hi : (n:ℚ) ≤ 7 := by exact_mod_cast hs
    exact lt_of_le_of_lt (mul_le_mul hi (pow_le_pow_left₀ hp hm 2) (sq_nonneg _) (by norm_num)) (by norm_num)
  by_cases he : n = 8
  · subst n
    unfold density at hm ⊢
    norm_num at hm ⊢
    have h52 : (C.card:ℚ) < 52 := by linarith
    have h51 : C.card ≤ 51 := by
      have : C.card < 52 := by exact_mod_cast h52
      omega
    have t : (C.card:ℚ) ≤ 51 := by exact_mod_cast h51
    nlinarith only [pow_le_pow_left₀ (Nat.cast_nonneg _) t 2]
  obtain ⟨small,large,slope⟩ := checks n (by omega) hu
  by_cases hc : C.card < boundary n
  · have hb : (C.card:ℚ) ≤ ((boundary n-1:ℕ):ℚ) := by
      exact_mod_cast (show C.card ≤ boundary n-1 by omega)
    have hd : density C ≤ ((boundary n-1:ℕ):ℚ)*(2/3:ℚ)^n :=
      mul_le_mul_of_nonneg_right hb (pow_nonneg (by norm_num) n)
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ hp hd 2) (Nat.cast_nonneg _)) small
  have hb : (boundary n:ℚ) ≤ C.card := by exact_mod_cast le_of_not_gt hc
  have cap : (C.card:ℚ) ≤ 2*(3/2:ℚ)^n := by
    have t := mul_le_mul_of_nonneg_right hm (pow_nonneg (by norm_num : (0:ℚ) ≤ 3/2) n)
    unfold density at t
    rwa [mul_assoc,← mul_pow,show (2/3:ℚ)*(3/2)=1 by norm_num,one_pow,mul_one] at t
  have pos : 0 ≤ loss n := by unfold loss; split <;> norm_num
  have deriv := (mul_le_mul_of_nonneg_left (add_le_add_left cap (boundary n:ℚ)) pos)
  have step : loss n * ((C.card:ℚ) + boundary n) ≤ (8-tiltRate n)*2^n := by
    linarith only [deriv,slope]
  linarith only [large,tilted_quadratic h,mul_le_mul_of_nonneg_right step (sub_nonneg.mpr hb)]

end Contact399

namespace Contact399

theorem strict_all_lengths {n : ℕ} {C : Finset (W n)} (h : Trifferent C) :
    (n:ℚ)*density C^2 < 32 := by
  by_cases hn : 29 ≤ n
  · exact strict_signed h hn
  exact strict_below_29 h (by omega)

end Contact399

namespace Trifference
theorem four_sqrt_two_all (n : ℕ) (C : Finset (Fin n → Fin 3))
    (h : ∀ x ∈ C, ∀ y ∈ C, ∀ z ∈ C, x ≠ y → x ≠ z → y ≠ z →
      ∃ i, x i ≠ y i ∧ x i ≠ z i ∧ y i ≠ z i) :
    Real.sqrt n * (C.card * (2/3:ℝ)^n) < 4 * Real.sqrt 2 := by

  have q := Contact399.strict_all_lengths (C := C) h
  unfold Contact399.density at q
  have qr := (Rat.cast_lt (K := ℝ)).mpr q
  push_cast at qr
  by_contra! bad
  have b := pow_le_pow_left₀ (mul_nonneg (by norm_num : (0:ℝ) ≤ 4) (Real.sqrt_nonneg _)) bad 2
  rw [mul_pow, mul_pow, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2),
    Real.sq_sqrt (Nat.cast_nonneg n)] at b
  linarith only [b,qr]

end Trifference

#print axioms Trifference.four_sqrt_two_all
