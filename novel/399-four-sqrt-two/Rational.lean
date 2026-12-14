module
public import SizeMoment

@[expose] public section
set_option autoImplicit false
namespace Contact399
variable {n : ℕ} {C : Finset (W n)}

theorem decay_five (hn : 700 ≤ n) :
    6/25 * (n : ℚ)^5 * (29/30:ℚ)^n ≤ 2048 := by
  induction n, hn using Nat.le_induction with
  | base => norm_num; decide +kernel
  | succ n hn ih =>
    have big : (700 : ℚ) ≤ n := by exact_mod_cast hn
    have e := pow_le_pow_left₀ (show (0:ℚ) ≤ n + 1 by linarith)
      (show (n : ℚ)+1 ≤ (201/200:ℚ)*n by linarith) 5
    have step : ((n : ℚ)+1)^5 * (29/30) ≤ (n : ℚ)^5 := by
      linarith only [e,pow_nonneg (Nat.cast_nonneg (α := ℚ) n) 5]
    rw [Nat.cast_add,Nat.cast_one,pow_succ (29/30:ℚ)]
    linarith only [ih,mul_le_mul_of_nonneg_right step
      (pow_nonneg (by norm_num : (0:ℚ) ≤ 29/30) n)]

theorem envelope_error (h : Trifferent C) (hn : 700 ≤ n) :
    (n : ℚ)^4 * (((n : ℚ) - 16) * density C ^ 2 + 32 * density C + defect C - 32) ≤ 2048 := by
  have big : (700:ℚ) ≤ n := by exact_mod_cast hn
  have sm := strict_size h (by omega)
  have h4 : density C ^ 2 ≤ 1/20 := by
    linarith only [sm,mul_le_mul_of_nonneg_right big (sq_nonneg (density C))]
  have h2 : density C ≤ 9/40 := by nlinarith
  have pos := pow_nonneg (by norm_num : (0:ℚ) ≤ 29/30) n
  have tail : (27/32:ℚ)^n ≤ 1/10 * (29/30:ℚ)^n := by
    have r := pow_le_pow_of_le_one (by norm_num : (0:ℚ) ≤ 405/464)
      (by norm_num : (405/464:ℚ) ≤ 1) (show 20 ≤ n by omega)
    have r' : (405/464:ℚ)^n ≤ 1/10 := by norm_num at r; linarith
    have t := mul_le_mul_of_nonneg_right r' pos
    rw [← mul_pow] at t
    norm_num at t
    exact t
  have e1 := mul_le_mul (pow_le_pow_left₀ (by norm_num : (0:ℚ) ≤ 28/29)
    (by norm_num : (28/29:ℚ) ≤ 29/30) n) h4 (sq_nonneg _) pos
  have e2 := mul_le_mul_of_nonneg_left h2 pos
  have e3 := mul_le_mul tail h4 (sq_nonneg _) (mul_nonneg (by norm_num) pos)
  have e : ((n : ℚ) - 16) * density C ^ 2 + 32 * density C + defect C - 32 ≤
      6/25 * n * (29/30:ℚ)^n := by
    linarith only [finite_size h,e3,pos,mul_le_mul_of_nonneg_left e1
      (Nat.cast_nonneg (α := ℚ) n),mul_le_mul_of_nonneg_left e2
      (Nat.cast_nonneg (α := ℚ) n),mul_le_mul_of_nonneg_right big pos]
  linarith only [mul_le_mul_of_nonneg_left e (pow_nonneg (Nat.cast_nonneg (α := ℚ) n) 4),
    decay_five hn]
end Contact399

namespace Trifference
private theorem envelope_sq (x m : ℚ) (hx : 700 ≤ x)
    (e : x^4*((x-16)*m^2+32*m-32) ≤ 2048) :
    x * (x-4)^2 * ((x-16)*m+16)^2 ≤ 32 * ((x-4)^2-8)^2 := by
  have pos : 0 ≤ x := by linarith
  have p16 : 0 ≤ x-16 := by linarith
  have p4 : 0 ≤ x-4 := by linarith
  have b : x * (x-4)^2 * (x-16) ≤ x^4 := by
    have t := mul_le_mul (pow_le_pow_left₀ p4 (show x-4 ≤ x by linarith) 2)
      (show x-16 ≤ x by linarith) p16 (sq_nonneg x)
    linarith only [mul_le_mul_of_nonneg_left t pos]
  have u : x * (x-4)^2 * (x-16) * ((x-16)*m^2+32*m-32) ≤ 2048 := by
    rcases le_total 0 ((x-16)*m^2+32*m-32) with a | a
    · exact (mul_le_mul_of_nonneg_right b a).trans e
    · exact (mul_nonpos_of_nonneg_of_nonpos
        (mul_nonneg (mul_nonneg pos (sq_nonneg _)) p16) a).trans (by norm_num)
  linarith only [u]

/-- A rational correction to the square-root envelope, with denominators cleared. -/
theorem rational_envelope (n : ℕ) (hn : 700 ≤ n) (C : Finset (Fin n → Fin 3))
    (h : ∀ x ∈ C, ∀ y ∈ C, ∀ z ∈ C, x ≠ y → x ≠ z → y ≠ z →
      ∃ i, x i ≠ y i ∧ x i ≠ z i ∧ y i ≠ z i) :
    Real.sqrt n * ((n : ℝ)-4) * (((n : ℝ)-16) * (C.card * (2/3:ℝ)^n) + 16) ≤
      4 * Real.sqrt 2 * (((n : ℝ)-4)^2-8) := by
  have q := envelope_sq n (Contact399.density C) (by exact_mod_cast hn) (by
    linarith only [Contact399.envelope_error (C := C) h hn,
      mul_nonneg (pow_nonneg (Nat.cast_nonneg (α := ℚ) n) 4) (Contact399.defect_nonneg C)])
  unfold Contact399.density at q
  have qr := (Rat.cast_le (K := ℝ)).mpr q
  push_cast at qr
  have big : (700:ℝ) ≤ n := by exact_mod_cast hn
  have pos := mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 4) (Real.sqrt_nonneg 2))
    (show (0:ℝ) ≤ ((n:ℝ)-4)^2-8 by nlinarith)
  by_contra! gt
  have bs := pow_lt_pow_left₀ gt pos (by decide : 2 ≠ 0)
  rw [mul_pow,mul_pow,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2),
    mul_pow,mul_pow,Real.sq_sqrt (Nat.cast_nonneg n)] at bs
  linarith only [bs,qr]

private theorem truncateEnvelope (x m s r : ℝ) (hx : 700 ≤ x) (hs : 26 ≤ s)
    (hr : 0 ≤ r) (hr6 : r ≤ 6)
    (q : s * (x-4) * ((x-16)*m+16) ≤ r * ((x-4)^2-8)) :
    s * (x^4*m+16*x^3+256*x^2+4096*x+65536) ≤
      r * (x^4+12*x^3+184*x^2+2912*x+46464) := by
  have px : 0 ≤ x := by linarith
  have b : s * x^3 * ((x-16)*m+16) ≤ r * (x^4-4*x^3-8*x^2-32*x-128) := by
    apply (mul_le_mul_iff_right₀ (show 0 < x-4 by linarith)).mp
    linarith only [mul_le_mul_of_nonneg_left q (pow_nonneg px 3),hr]
  apply (mul_le_mul_iff_right₀ (show 0 < x-16 by linarith)).mp
  linarith only [mul_le_mul_of_nonneg_left b px,hs,hr6]

/-- Explicit nine-term upper estimate at every length from 700 on. -/
theorem ninth_order (n : ℕ) (hn : 700 ≤ n) (C : Finset (Fin n → Fin 3))
    (h : ∀ x ∈ C, ∀ y ∈ C, ∀ z ∈ C, x ≠ y → x ≠ z → y ≠ z →
      ∃ i, x i ≠ y i ∧ x i ≠ z i ∧ y i ≠ z i) :
    Real.sqrt n * ((n:ℝ)^4 * (C.card * (2/3:ℝ)^n) + 16*n^3 + 256*n^2 + 4096*n + 65536) ≤
      4 * Real.sqrt 2 * ((n:ℝ)^4 + 12*n^3 + 184*n^2 + 2912*n + 46464) := by
  have big : (700:ℝ) ≤ n := by exact_mod_cast hn
  refine truncateEnvelope _ _ _ _ big ?_ (mul_nonneg (by norm_num) (Real.sqrt_nonneg _))
    ?_ (rational_envelope n hn C h)
  · nlinarith [Real.sqrt_nonneg (n:ℝ),Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) n)]
  · nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]

end Trifference
