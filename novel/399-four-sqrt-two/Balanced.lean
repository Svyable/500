module

public import SizeMoment
public import SharpDecay

@[expose] public section
namespace Contact399
open Finset
open scoped Classical
variable {n : ℕ} {C : Finset (W n)}

-- Reciprocal rescaling preserves the product used in the projection estimate.
theorem cost_balanced (C : Finset (W n)) (I : Finset (Fin n)) :
    ((I.card : ℚ) - 4) * ((C.card : ℚ)^2 * (1/3:ℚ)^I.card) ≤
    ((I.card : ℚ) - 4) * coll C I +
    (I.card : ℚ) / 2 * (3 * U C.card n I.card + V C.card n I.card / 3) +
    512 * (C.card : ℚ)^2 * (1/8:ℚ)^I.card := by
  have range := coll_range C I
  refine weighted_size le_rfl range.1 (projection C I) range.2 ?_ ?_ ?_ ?_
  · exact mul_nonneg (sq_nonneg _) (pow_nonneg (by norm_num) _)
  · unfold U
    exact mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg (sq_nonneg _) (pow_nonneg (by norm_num) _)) (pow_nonneg (by norm_num) _))
  · unfold V
    exact div_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (by norm_num) _)) (pow_nonneg (by norm_num) _)) (by norm_num)
  · unfold U V
    calc
      _ = (C.card : ℚ)^3 * ((24/29:ℚ)^n * (29/24:ℚ)^n) *
            ((5/9:ℚ)^I.card * (3/5:ℚ)^I.card) := by ring
      _ = _ := by rw [← mul_pow,← mul_pow]; norm_num; ring

theorem lower_balanced (C : Finset (W n)) :
    ((n : ℚ) / 4 - 4) * (C.card : ℚ)^2 * (4/3:ℚ)^n ≤
      (∑ I, ((I.card : ℚ) - 4) * coll C I) +
      (n : ℚ) / 2 * (15/14 * (C.card : ℚ)^2 * (24/29:ℚ)^n * (14/9:ℚ)^n +
        1/8 * C.card * (29/24:ℚ)^n * (8/5:ℚ)^n) +
      512 * (C.card : ℚ)^2 * (9/8:ℚ)^n := by
  have he := sum_le_sum (s := univ) fun I _ => cost_balanced C I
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
      (I.card : ℚ) / 2 * (3 * U C.card n I.card + V C.card n I.card / 3) =
      (3 * (C.card : ℚ)^2 * (24/29:ℚ)^n / 2) * ((I.card : ℚ) * (5/9:ℚ)^I.card) +
      ((C.card : ℚ) * (29/24:ℚ)^n / 6) * ((I.card : ℚ) * (3/5:ℚ)^I.card) := by
    unfold U V
    ring
  have f5 := first5 (univ : Finset (Fin n))
  have f3 := first3 (univ : Finset (Fin n))
  simp only [powerset_univ,card_univ,Fintype.card_fin] at f5 f3
  simp only [e,sum_add_distrib,← mul_sum,s,f5,f3] at he
  norm_num at he ⊢
  linarith only [he]

theorem finite_balanced (h : Trifferent C) :
    ((n : ℚ) - 16) * density C ^ 2 + 32 * density C + defect C ≤
      32 + 2 * n * (15/14 * (28/29:ℚ)^n * density C ^ 2 + 1/8 * (29/30:ℚ)^n * density C) +
      2048 * (27/32:ℚ)^n * density C ^ 2 := by
  have dh : defect C * (2 * 3^n) = (deviation C : ℚ) := by
    exact div_mul_cancel₀ _ (ne_of_gt (mul_pos (by norm_num) (pow_pos (by norm_num) _)))
  have low := lower_balanced C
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
  rw [mul_assoc (15/14 * (C.card : ℚ)^2),eq] at low
  apply (mul_le_mul_iff_right₀ (pow_pos (by norm_num : (0:ℚ) < 3) n)).mp
  linarith only [low,high,dh,f,g1,g2,g3,congrArg (fun x : ℚ => n*x) g1,
    congrArg (fun x : ℚ => n*x) g2,congrArg (fun x : ℚ => n*x) g4]

def balA (n : ℕ) : ℚ := 15/7*n*(28/29:ℚ)^n + 2048*(27/32:ℚ)^n
def balB (n : ℕ) : ℚ := 1/4*n*(29/30:ℚ)^n


set_option maxRecDepth 4096
set_option maxHeartbeats 1500000

theorem balanced_cost (n : ℕ) (hn : 484 ≤ n) :
    scale n * balA n ≤ 989/100 * (36/37:ℚ)^(n-484) ∧
    scale n * balB n ≤ 2051/1000 * (36/37:ℚ)^(n-484) := by
  induction n, hn using Nat.le_induction with
  | base => decide +kernel
  | succ n hn ih =>
    have big : (484:ℚ) ≤ n := by exact_mod_cast hn
    have step (r : ℚ) (hr : 0 ≤ r) (hu : r ≤ 29/30) :
        scale (n+1) * ((n:ℚ)+1) * r^(n+1) ≤
          36/37 * (scale n * n * r^n) ∧
        scale (n+1) * r^(n+1) ≤ 36/37 * (scale n * r^n) := by
      have a : (n:ℚ)+1 ≤ 485/484*n := by linarith
      have b : (n:ℚ)+1-16 ≤ 469/468*(n-16) := by linarith
      have c : scale (n+1) ≤ (485/484)*(469/468)*scale n := by
        unfold scale
        push_cast
        linarith only [mul_le_mul a b (by linarith) (by linarith)]
      have p : 0 ≤ scale (n+1) := by
        unfold scale
        push_cast
        exact mul_nonneg (by linarith) (by linarith)
      have d := mul_le_mul c a (by linarith) (p.trans c)
      rw [pow_succ]
      constructor
      · have e := mul_le_mul_of_nonneg_left hu
          (mul_nonneg p (show 0 ≤ (n:ℚ)+1 by linarith))
        have f : scale (n+1)*((n:ℚ)+1)*r ≤ 36/37*(scale n*n) := by
          linarith only [d,e,mul_nonneg p (show 0 ≤ (n:ℚ)+1 by linarith)]
        linarith only [mul_le_mul_of_nonneg_right f (pow_nonneg hr n)]
      · have f : scale (n+1)*r ≤ 36/37*scale n := by
          linarith only [c,p,mul_le_mul_of_nonneg_left hu p]
        linarith only [mul_le_mul_of_nonneg_right f (pow_nonneg hr n)]
    rw [show n+1-484 = n-484+1 by omega, pow_succ]
    unfold balA balB at *
    push_cast
    constructor
    · linarith only [ih.1,(step (28/29) (by norm_num) (by norm_num)).1,
        (step (27/32) (by norm_num) (by norm_num)).2]
    · linarith only [ih.2,(step (29/30) (by norm_num) le_rfl).1]

/-- The signed moment with positive defect permits a violation at 483. -/
theorem obstruction483 :
    ∃ m : ℚ, 0 ≤ m ∧ m ≤ 2 ∧
      (483-16)*m^2 + 32*m + 1/20000000 ≤ 32 + balA 483*m^2 + balB 483*m ∧
      1 < 483 * (((483-16)*m+16)^2 - 32*(483-8)) := by
  exact ⟨2297393758/10000000000, by decide +kernel⟩

end Contact399

namespace Contact399
set_option maxHeartbeats 1000000

theorem balanced_square (n : ℕ) (hn : 484 ≤ n) (m δ : ℚ) (hd : 0 ≤ δ) (hm : 0 ≤ m)
    (h : ((n:ℚ)-16)*m^2 + 32*m + δ ≤ 32 + balA n*m^2 + balB n*m) :
    (n:ℚ) * ((((n:ℚ)-16)*m+16)^2 - 32*((n:ℚ)-8)) + scale n * δ <
      (36/37:ℚ)^(n-484) := by
  obtain ⟨ha,hb⟩ := balanced_cost n hn
  have big : (484:ℚ) ≤ n := by exact_mod_cast hn
  have hs : 1000 ≤ scale n := by
    unfold scale
    nlinarith
  have hp := pow_pos (show (0:ℚ) < 36/37 by norm_num) (n-484)
  have hu := pow_le_one₀ (n := n-484) (show (0:ℚ) ≤ 36/37 by norm_num)
    (show (36:ℚ)/37 ≤ 1 by norm_num)
  have a : balA n ≤ 1/100 := by
    by_contra! ht
    linarith only [ha,hu,mul_le_mul_of_nonneg_right hs (show 0 ≤ balA n by linarith),ht]
  have b : balB n ≤ 1/100 := by
    by_contra! ht
    linarith only [hb,hu,mul_le_mul_of_nonneg_right hs (show 0 ≤ balB n by linarith),ht]
  have cap : m ≤ 23/100 := by
    by_contra! ht
    linarith only [h,hd,ht,sq_nonneg (m-23/100),mul_le_mul_of_nonneg_right big (sq_nonneg m),
      mul_le_mul_of_nonneg_right a (sq_nonneg m),mul_le_mul_of_nonneg_right b hm]
  have aux : 989/100*m^2 + 2051/1000*m < 1 := by
    linarith only [cap,mul_le_mul_of_nonneg_right cap hm]
  have s := mul_le_mul_of_nonneg_left h (show 0 ≤ scale n by linarith)
  have t := mul_le_mul_of_nonneg_right ha (sq_nonneg m)
  have u := mul_le_mul_of_nonneg_right hb hm
  unfold scale at s t u ⊢
  linarith only [s,t,u,mul_lt_mul_of_pos_right aux hp]

end Contact399

namespace Contact399
variable {n : ℕ} {C : Finset (W n)}

theorem balanced_moment (h : Trifferent C) :
    ((n:ℚ)-16)*density C^2 + 32*density C + defect C ≤
      32 + balA n*density C^2 + balB n*density C := by
  unfold balA balB
  linarith only [finite_balanced h]

theorem square_with_defect (h : Trifferent C) (hn : 484 ≤ n) :
    (n:ℚ) * ((((n:ℚ)-16)*density C+16)^2 - 32*((n:ℚ)-8)) +
      scale n * defect C < (36/37:ℚ)^(n-484) := by
  exact balanced_square n hn _ _ (defect_nonneg C) (density_bounds h).1 (balanced_moment h)

theorem square_bound_484 (h : Trifferent C) (hn : 484 ≤ n) :
    (n:ℚ) * ((((n:ℚ)-16)*density C+16)^2 - 32*((n:ℚ)-8)) ≤ 1 := by
  have big : (484:ℚ) ≤ n := by exact_mod_cast hn
  have hs : 0 ≤ scale n := mul_nonneg (Nat.cast_nonneg _) (by linarith)
  linarith only [square_with_defect h hn, mul_nonneg hs (defect_nonneg C),
    pow_le_one₀ (n := n-484) (show (0:ℚ) ≤ 36/37 by norm_num)
      (show (36:ℚ)/37 ≤ 1 by norm_num)]

end Contact399

namespace Contact399
set_option maxRecDepth 4096
set_option maxHeartbeats 2000000

/-- At 483 a small amount of actual cubic deviation suffices. -/
theorem square_bound_483 {C : Finset (W 483)} (h : Trifferent C)
    (hd : 1/9000000 ≤ defect C) :
    483 * (((483-16)*density C+16)^2 - 32*(483-8)) ≤ 1 := by
  have ab : 483*467*balA 483 ≤ 1017/100 ∧
      483*467*balB 483 ≤ 2108/1000 := by decide +kernel
  have t : 467*density C^2 + 32*density C + defect C ≤
      32 + balA 483*density C^2 + balB 483*density C := by
    simpa only [Nat.cast_ofNat, show (483:ℚ)-16 = 467 by norm_num] using balanced_moment h
  have hm := (density_bounds h).1
  have q := mul_le_mul_of_nonneg_right ab.1 (sq_nonneg (density C))
  have r := mul_le_mul_of_nonneg_right ab.2 hm
  have cap : density C ≤ 23/100 := by
    by_contra! ht
    linarith only [t,hd,q,r,ht,sq_nonneg (density C-23/100)]
  linarith only [t,hd,q,r,cap,mul_le_mul_of_nonneg_right cap hm]
end Contact399
