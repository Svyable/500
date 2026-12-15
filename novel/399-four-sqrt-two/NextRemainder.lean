module

public import GeometricSquare
public import Balanced
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Tactic.LinearCombination

@[expose] public section

namespace TrifferenceNext

/-- Exact square-root envelope, from squaring the rational majorant. -/
theorem sqrt_envelope (x m s r : ℝ) (hx : 484 ≤ x)
    (hsq : s^2 = x) (hr : 0 ≤ r) (hrq : r^2 = 32)
    (q : x * (((x - 16) * m + 16)^2 - 32 * (x - 8)) ≤ 1) :
    s*((x-16)*m+16) ≤ r*(x-4-(511/64)*(1/x)) := by
  have hx0 : 0 < x := by linarith
  set v : ℝ := 1 / x with hv
  have hvx : x * v = 1 := by rw [hv, mul_one_div_cancel hx0.ne']
  have hv0 : 0 ≤ v := by positivity
  have hv1 : v ≤ 1 := by
    rw [hv, div_le_iff₀ hx0]
    linarith
  let c : ℝ := 511/64
  have hc : 0 ≤ c := by norm_num [c]
  have hcV : c * v ≤ 8 :=
    (mul_le_mul_of_nonneg_left hv1 hc).trans (by norm_num [c])
  have hy : 0 ≤ r*(x-4-c*v) := mul_nonneg hr (by linarith)
  have hs1 : (s*((x-16)*m+16))^2 ≤ 32*x*(x-8)+1 := by
    rw [mul_pow, hsq]
    linarith only [q]
  have hyp : 32*x*(x-8)+1 ≤ (r*(x-4-c*v))^2 := by
    rw [mul_pow, hrq]
    have he : 32*(x-4-c*v)^2 - (32*x*(x-8)+1) = 256*c*v+32*(c*v)^2 := by
      unfold c
      linear_combination -(511:ℝ)/1 * hvx
    linarith [mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 256) hc) hv0, sq_nonneg (c*v)]
  change s*((x-16)*m+16) ≤ r*(x-4-c*v)
  by_contra! h
  exact (not_lt_of_ge (hs1.trans hyp)) (pow_lt_pow_left₀ h hy (by decide : 2 ≠ 0))

/-- A fourth-order improvement from the certified rational square inequality. -/
theorem sharper_core (x m s r : ℝ) (hx : 484 ≤ x)
    (hs : 22 ≤ s) (hsq : s^2 = x) (hr : 0 ≤ r) (hr6 : r ≤ 6) (hrq : r^2 = 32)
    (q : x * (((x - 16) * m + 16)^2 - 32 * (x - 8)) ≤ 1) :
    s * (x * m + 16 + 256 / x) ≤ r * (x + 12 + (184 + 1/64) / x) := by
  have hx0 : 0 < x := by linarith
  set v : ℝ := 1 / x with hv
  have hvx : x * v = 1 := by rw [hv, mul_one_div_cancel hx0.ne']
  have hv0 : 0 ≤ v := by positivity
  let c : ℝ := 511/64
  have hb : s*((x-16)*m+16) ≤ r*(x-4-c*v) := sqrt_envelope x m s r hx hsq hr hrq q
  have htail : r*(184+1/64:ℝ) ≤ 256*s := by
    linarith [mul_le_mul_of_nonneg_right hr6 (by norm_num : (0:ℝ) ≤ 184+1/64)]
  have hE : 0 ≤ 16*v * (256*s-r*(184+1/64:ℝ)) := by
    positivity
  have he : (x-16)*(r*(x+12+(184+1/64)*v)-s*(x*m+16+256*v)) =
      x*(r*(x-4-c*v)-s*((x-16)*m+16)) + 16*v*(256*s-r*(184+1/64)) := by
    unfold c
    linear_combination ((192:ℝ)*r-256*s) * hvx
  have hT : 0 ≤ (x-16)*(r*(x+12+(184+1/64)*v)-s*(x*m+16+256*v)) := by
    rw [he]
    exact add_nonneg (mul_nonneg hx0.le (sub_nonneg.mpr hb)) hE
  have := (mul_nonneg_iff_of_pos_left (show 0 < x-16 by linarith)).mp hT
  rw [div_eq_mul_one_div 256 x, div_eq_mul_one_div (184 + 1/64) x]
  change s * (x*m+16+256*v) ≤ r*(x+12+(184+1/64)*v)
  linarith

/-- A simpler strictly stronger remainder at the original threshold. -/
theorem subtract223_core (x m s r : ℝ) (hx : 768 ≤ x)
    (hs : 0 ≤ s) (hsq : s^2 = x) (hr : 0 ≤ r) (hrq : r^2 = 32)
    (q : x * (((x - 16) * m + 16)^2 - 32 * (x - 8)) ≤ 1) :
    s * (x * m + 16 + 223 / x) ≤ r * (x + 12) := by
  have hx0 : 0 < x := by linarith
  have hs0 : 0 < s := by
    by_contra! h
    have hh := le_antisymm h hs
    rw [hh, zero_pow (by decide)] at hsq
    linarith
  have hslo : (277/10:ℝ) ≤ s := by nlinarith
  have hrhi : r ≤ (198/35:ℝ) := by nlinarith
  have hp : 0 ≤ 33*s^2+3568-(184+1/64:ℝ)*r*s := by
    have h1 := mul_nonneg (show 0 ≤ s-277/10 by linarith)
      (show 0 ≤ 33*(s+277/10)-(184+1/64:ℝ)*(198/35) by linarith)
    have h2 := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hrhi (by norm_num : (0:ℝ) ≤ 184+1/64)) hs
    nlinarith
  set v : ℝ := 1 / x with hv
  have hvx : x*v=1 := by rw [hv, mul_one_div_cancel hx0.ne']
  have hvs : v*s*s=1 := by
    calc v*s*s = x*v := by rw [← hsq]; ring
         _ = 1 := hvx
  have hd : 0 ≤ s*(33+3568*v)-r*(184+1/64) := by
    apply nonneg_of_mul_nonneg_left _ hs0
    nlinarith only [hp, hvs]
  have hb := sqrt_envelope x m s r (by linarith) hsq hr hrq q
  have he : (x-16)*(r*(x+12)-s*(x*m+16+223*v)) =
      x*(r*(x-4-(511/64)*v)-s*((x-16)*m+16)) + (s*(33+3568*v)-r*(184+1/64)) := by
    linear_combination ((511/64:ℝ)*r-223*s) * hvx
  have ht : 0 ≤ (x-16)*(r*(x+12)-s*(x*m+16+223*v)) := by
    rw [he]
    exact add_nonneg (mul_nonneg hx0.le (sub_nonneg.mpr hb)) hd
  have := (mul_nonneg_iff_of_pos_left (show 0 < x-16 by linarith)).mp ht
  rw [div_eq_mul_one_div 223 x]
  change s*(x*m+16+223*v) ≤ r*(x+12)
  linarith

end TrifferenceNext

#print axioms TrifferenceNext.sharper_core


#print axioms TrifferenceNext.subtract223_core


namespace Trifference

/-- A fourth-order subtraction at the certified original threshold. -/
theorem explicit_bound_subtract223 (n : ℕ) (hn : 768 ≤ n)
    (C : Finset (Fin n → Fin 3))
    (h : ∀ x ∈ C, ∀ y ∈ C, ∀ z ∈ C, x ≠ y → x ≠ z → y ≠ z →
      ∃ i, x i ≠ y i ∧ x i ≠ z i ∧ y i ≠ z i) :
    Real.sqrt n * ((n : ℝ) * (C.card * (2/3:ℝ)^n) + 16 + 223 / n) ≤
      4 * Real.sqrt 2 * ((n : ℝ) + 12) := by
  have q := Contact399.square_bound (C := C) h hn
  unfold Contact399.density at q
  have qr := (Rat.cast_le (K := ℝ)).mpr q
  push_cast at qr
  apply TrifferenceNext.subtract223_core _ _ _ _ (by exact_mod_cast hn)
    (Real.sqrt_nonneg _) (Real.sq_sqrt (Nat.cast_nonneg n))
    (mul_nonneg (by norm_num) (Real.sqrt_nonneg _))
  · rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  · exact qr

/-- Explicit lower-order correction, whose coefficient at order n⁻² tends to −256. -/
theorem explicit_bound_subtract256 (n : ℕ) (hn : 484 ≤ n)
    (C : Finset (Fin n → Fin 3))
    (h : ∀ x ∈ C, ∀ y ∈ C, ∀ z ∈ C, x ≠ y → x ≠ z → y ≠ z →
      ∃ i, x i ≠ y i ∧ x i ≠ z i ∧ y i ≠ z i) :
    Real.sqrt n * ((n : ℝ) * (C.card * (2/3:ℝ)^n) + 16 + 256 / n) ≤
      4 * Real.sqrt 2 * ((n : ℝ) + 12 + (184 + 1/64) / n) := by
  have q := Contact399.square_bound_484 (C := C) h hn
  unfold Contact399.density at q
  have qr := (Rat.cast_le (K := ℝ)).mpr q
  push_cast at qr
  have hs : 22 ≤ Real.sqrt (n : ℝ) := by
    have hn' : (484 : ℝ) ≤ n := by exact_mod_cast hn
    nlinarith [Real.sqrt_nonneg (n : ℝ), Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) n)]
  have hr : 4 * Real.sqrt 2 ≤ 6 := by
    nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]
  apply TrifferenceNext.sharper_core _ _ _ _ (by exact_mod_cast hn) hs
    (Real.sq_sqrt (Nat.cast_nonneg n)) (mul_nonneg (by norm_num) (Real.sqrt_nonneg _)) hr
  · rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  · exact qr

end Trifference

#print axioms Trifference.explicit_bound_subtract223
#print axioms Trifference.explicit_bound_subtract256

namespace TrifferenceNext

/-- The scalar square inequality alone cannot imply the 224 correction at n=768. -/
theorem scalar_barrier_224 :
    ∃ m : ℝ, 0 ≤ m ∧
      768 * (((768 - 16) * m + 16)^2 - 32 * (768 - 8)) ≤ 1 ∧
      4 * Real.sqrt 2 * (768 + 12) < Real.sqrt 768 * (768 * m + 16 + 224 / 768) := by
  refine ⟨186101 / 1000000, by norm_num, by norm_num, ?_⟩
  have h1 : (0:ℝ) ≤ Real.sqrt 768 := Real.sqrt_nonneg _
  have h2 : (0:ℝ) ≤ Real.sqrt 2 := Real.sqrt_nonneg _
  have hsq1 := Real.sq_sqrt (show (0:ℝ) ≤ 768 by norm_num)
  have hsq2 := Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)
  by_contra! h
  have hn := pow_le_pow_left₀ (show 0 ≤ Real.sqrt 768 * (768 * (186101 / 1000000) + 16 + 224/768) by positivity) h 2
  rw [mul_pow, hsq1, mul_assoc (4:ℝ), mul_comm (Real.sqrt 2), ← mul_assoc, mul_pow, mul_pow, hsq2] at hn
  norm_num at hn

end TrifferenceNext
#print axioms TrifferenceNext.scalar_barrier_224
