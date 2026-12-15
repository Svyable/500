module

public import Projection

@[expose] public section

/-!
# ProofAtlas 399, upper bound for unrestricted trifferent codes
All estimates are finite inequalities over the rationals.
-/
set_option autoImplicit false
namespace Contact399
open Finset
variable {n : ℕ} {C : Finset (W n)}

def density (C : Finset (W n)) : ℚ := C.card * (2/3:ℚ)^n

theorem density_bounds (h : Trifferent C) : 0 ≤ density C ∧ density C ≤ 2 := by
  unfold density
  constructor
  · exact mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (by norm_num) _)
  have hi : (C.card : ℚ) * 2^n ≤ ∑ _q : W n, (2:ℚ) := by
    rw [← incidence C]
    exact sum_le_sum fun q _ => by exact_mod_cast box_size h q
  simp only [W,sum_const,card_univ,Fintype.card_fun,Fintype.card_fin,nsmul_eq_mul,
    Nat.cast_pow,Nat.cast_ofNat] at hi
  apply (mul_le_mul_iff_left₀ (pow_pos (by norm_num : (0:ℚ) < 3) n)).mp
  rw [mul_assoc,← mul_pow, show (2/3:ℚ)*3=2 by norm_num,mul_comm (2:ℚ)]
  exact hi

noncomputable def defect (C : Finset (W n)) : ℚ := (deviation C : ℚ) / (2 * 3^n)

theorem defect_nonneg (C : Finset (W n)) : 0 ≤ defect C :=
  div_nonneg (by exact_mod_cast deviation_nonneg C)
    (mul_nonneg (by norm_num) (pow_nonneg (by norm_num) _))

/-- An explicit signed-moment bound. The three error bases are all below one. -/
theorem finite_bound (h : Trifferent C) :
    ((n : ℚ) - 16) * density C ^ 2 + 32 * density C + defect C ≤
      32 + 2 * n * ((28/29:ℚ)^n * density C ^ 2 + (29/30:ℚ)^n * density C) +
      256 * (15/16:ℚ)^n * density C ^ 2 := by
  have dh : defect C * (2 * 3^n) = (deviation C : ℚ) := by
    exact div_mul_cancel₀ _ (ne_of_gt (mul_pos (by norm_num) (pow_pos (by norm_num) _)))
  have low := lower C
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
  have g3 := g (15/16)
  have g4 := congrArg (fun x : ℚ => (29/30:ℚ)^n * x) f
  have t : (29/30:ℚ)^n * ((C.card : ℚ) * 2^n) =
      C.card * (29/24:ℚ)^n * (8/5:ℚ)^n := by
    rw [mul_left_comm,mul_assoc (C.card : ℚ),← mul_pow,← mul_pow]
    norm_num
  change (29/30:ℚ)^n * (3^n * density C) = _ at g4
  rw [t] at g4
  norm_num at g1 g2 g3
  have eq : (24/29:ℚ)^n * (14/9:ℚ)^n = (112/87:ℚ)^n := by rw [← mul_pow]; norm_num
  rw [mul_assoc ((C.card : ℚ)^2),eq] at low
  apply (mul_le_mul_iff_right₀ (pow_pos (by norm_num : (0:ℚ) < 3) n)).mp
  linarith only [low,high,dh,f,g1,g2,g3,congrArg (fun x : ℚ => n*x) g1,
    congrArg (fun x : ℚ => n*x) g2,congrArg (fun x : ℚ => n*x) g4]

theorem decay (hn : 768 ≤ n) :
    16 * (n : ℚ)^3 * (29/30:ℚ)^n ≤ 1 := by
  induction n, hn using Nat.le_induction with
  | base => norm_num; decide +kernel
  | succ n hn ih =>
    have large : (768 : ℚ) ≤ n := by exact_mod_cast hn
    have e := pow_le_pow_left₀ (show (0:ℚ) ≤ n + 1 by linarith)
      (show (n : ℚ)+1 ≤ (101/100:ℚ)*n by linarith) 3
    have h3 : ((n : ℚ)+1)^3 * (29/30) ≤ (n : ℚ)^3 := by
      linarith only [e,pow_nonneg (Nat.cast_nonneg (α := ℚ) n) 3]
    rw [Nat.cast_add,Nat.cast_one,pow_succ (29/30:ℚ)]
    linarith only [ih,mul_le_mul_of_nonneg_right h3
      (pow_nonneg (by norm_num : (0:ℚ) ≤ 29/30) n)]

/-- A rational certificate of the third-order upper estimate, with no
unspecified error constant. Multiply the quadratic by n² to avoid division. -/
theorem third_order (h : Trifferent C) (hn : 768 ≤ n) :
    (n : ℚ)^2 * (((n : ℚ) - 16) * density C ^ 2 + 32 * density C + defect C - 32) ≤ 1 := by
  obtain ⟨hm,h2⟩ := density_bounds h
  have h4 : density C ^ 2 ≤ 4 := by nlinarith
  have big : (768:ℚ) ≤ n := by exact_mod_cast hn
  have e1 := mul_le_mul (pow_le_pow_left₀ (by norm_num : (0:ℚ) ≤ 28/29)
    (by norm_num : (28/29:ℚ) ≤ 29/30) n) h4 (sq_nonneg _)
    (pow_nonneg (by norm_num) _)
  have e2 := mul_le_mul_of_nonneg_left h2 (pow_nonneg (by norm_num : (0:ℚ) ≤ 29/30) n)
  have e3 := mul_le_mul (pow_le_pow_left₀ (by norm_num : (0:ℚ) ≤ 15/16)
    (by norm_num : (15/16:ℚ) ≤ 29/30) n) h4 (sq_nonneg _)
    (pow_nonneg (by norm_num) _)
  have e : ((n : ℚ) - 16) * density C ^ 2 + 32 * density C + defect C - 32 ≤
      16 * n * (29/30:ℚ)^n := by
    linarith only [finite_bound h,e3,pow_nonneg (by norm_num : (0:ℚ) ≤ 29/30) n,mul_le_mul_of_nonneg_left (add_le_add e1 e2)
      (Nat.cast_nonneg (α := ℚ) n),mul_le_mul_of_nonneg_right big
      (pow_nonneg (by norm_num : (0:ℚ) ≤ 29/30) n)]
  linarith only [mul_le_mul_of_nonneg_left e (sq_nonneg (n:ℚ)),decay hn]

end Contact399

namespace Contact399
variable {n : ℕ} {C : Finset (W n)}

/-- Square completion. The surplus above 32(n-8) is at most 1/n. -/
theorem square_bound (h : Trifferent C) (hn : 768 ≤ n) :
    (n : ℚ) * ((((n : ℚ) - 16) * density C + 16)^2 - 32*((n : ℚ) - 8)) ≤ 1 := by
  have big : (768:ℚ) ≤ n := by exact_mod_cast hn
  have weak : (n : ℚ)^2 * (((n : ℚ) - 16) * density C ^ 2 + 32 * density C - 32) ≤ 1 := by
    linarith only [third_order h hn,mul_nonneg (sq_nonneg (n:ℚ)) (defect_nonneg C)]
  have bd := mul_le_mul_of_nonneg_left weak
    (show (0:ℚ) ≤ n-16 by linarith)
  apply (mul_le_mul_iff_right₀ (show (0:ℚ) < n by linarith)).mp
  linarith only [bd]

/-- Public statement using only the code and pairwise inequalities on symbols.
The rational parameter t may be any upper approximation to √(32/n). -/
theorem unrestricted (n : ℕ) (hn : 768 ≤ n) (C : Finset (Fin n → Fin 3))
    (h : ∀ x ∈ C, ∀ y ∈ C, ∀ z ∈ C, x ≠ y → x ≠ z → y ≠ z →
      ∃ i, x i ≠ y i ∧ x i ≠ z i ∧ y i ≠ z i)
    (t : ℚ) (ht : 0 ≤ t) (ht2 : 32 ≤ n * t^2) :
    ((n : ℚ) - 16) * (C.card * (2/3:ℚ)^n) + 16 ≤ ((n : ℚ) - 4) * t := by
  have big : (768:ℚ) ≤ n := by exact_mod_cast hn
  have hh : Trifferent C := h
  change ((n : ℚ)-16) * density C + 16 ≤ _
  have sq : (((n : ℚ)-16) * density C + 16)^2 ≤ (((n : ℚ)-4)*t)^2 := by
    apply (mul_le_mul_iff_right₀ (show (0:ℚ) < n by linarith)).mp
    linarith only [square_bound hh hn,mul_le_mul_of_nonneg_right ht2 (sq_nonneg ((n:ℚ)-4))]
  have pos := mul_nonneg (show (0:ℚ) ≤ n-4 by linarith) ht
  by_contra! gt
  have a := sub_pos.mpr gt
  have b := add_pos_of_pos_of_nonneg (lt_of_le_of_lt pos gt) pos
  linarith only [sq,mul_pos a b]

end Contact399

namespace Contact399
variable {n : ℕ} {C : Finset (W n)}

theorem tail_coefficients (hn : 100 ≤ n) :
    2 * (n:ℚ) * (28/29:ℚ)^n + 256 * (15/16:ℚ)^n ≤ 32/5 ∧
    2 * (n:ℚ) * (29/30:ℚ)^n ≤ 27/4 := by
  induction n, hn using Nat.le_induction with
  | base => decide +kernel
  | succ n hn ih =>
    have big : (100:ℚ) ≤ n := by exact_mod_cast hn
    have step (r : ℚ) (hr : 0 ≤ r) (hl : r ≤ 29/30) :
        2 * (n + 1 : ℚ) * r^(n+1) ≤ 2 * (n:ℚ) * r^n := by
      rw [pow_succ]
      have he : ((n:ℚ) + 1) * r ≤ n := by
        linarith [mul_le_mul_of_nonneg_left hl (show (0:ℚ) ≤ n + 1 by linarith)]
      linarith only [mul_le_mul_of_nonneg_right he (pow_nonneg hr n)]
    have he : (15/16:ℚ)^(n+1) ≤ (15/16:ℚ)^n := by
      rw [pow_succ]
      linarith only [pow_nonneg (by norm_num : (0:ℚ) ≤ 15/16) n]
    rw [Nat.cast_add,Nat.cast_one]
    constructor
    · linarith only [step (28/29) (by norm_num) (by norm_num),he,ih.1]
    · exact (step (29/30) (by norm_num) le_rfl).trans ih.2

/-- An all-length example of the finite estimate above the threshold. -/
theorem half (h : Trifferent C) (hn : 100 ≤ n) : 2 * C.card * (2:ℕ)^n < 3^n := by
  obtain ⟨a,b⟩ := tail_coefficients hn
  have big : (100:ℚ) ≤ n := by exact_mod_cast hn
  have q : (388/5:ℚ) * density C ^ 2 + (101/4:ℚ) * density C ≤ 32 := by
    linarith only [finite_bound h,defect_nonneg C,mul_le_mul_of_nonneg_right a (sq_nonneg (density C)),
      mul_le_mul_of_nonneg_right b (density_bounds h).1,mul_le_mul_of_nonneg_right big (sq_nonneg (density C))]
  have small : 2 * density C < 1 := by
    by_contra! hn'
    linarith only [q,hn',sq_nonneg (density C - 1/2)]
  have key := mul_lt_mul_of_pos_right small (pow_pos (by norm_num : (0:ℚ) < 3) n)
  unfold density at key
  rw [mul_assoc (2:ℚ),mul_assoc (C.card : ℚ),← mul_pow,show (2/3:ℚ)*3=2 by norm_num,
    one_mul,← mul_assoc] at key
  exact_mod_cast key

end Contact399
