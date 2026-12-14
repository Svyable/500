import TrifferentCodes.Functional

/- Independent endpoint using the functional inequalities of Girardi,
Della Fiore, Lami and Dalai, Zenodo 10.5281/zenodo.25136973. -/
open Finset Trifferent

namespace Atlas399

private lemma absorb {u d : ℝ} (h : u + 7 ≤ -d + -d) :
    128 * Real.exp u ≤ Real.exp (-d) ^ 2 := by
  have a := Real.add_one_le_exp (1 : ℝ)
  have b := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1+1) a 7
  rw [← Real.exp_natCast_mul] at b
  norm_num at b
  rw [sq, ← Real.exp_add]
  calc
    _ ≤ Real.exp 7 * Real.exp u := mul_le_mul_of_nonneg_right b (Real.exp_pos _).le
    _ ≤ _ := by rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by linarith)

/-- A finite bound with a constant prefactor independent of length. -/
theorem density_gap (n : ℕ) (hn : 10^7 ≤ n) (C : Finset (Fin n → Fin 3))
    (hc : IsTrifferent C) :
    (C.card : ℝ) * (2/3:ℝ)^n < Real.exp (4 - 10397/10^14 * n) := by
  let d : ℝ := 10397/10^14 * n - 4
  rw [show (4:ℝ) - 10397/10^14 * n = -d by unfold d; ring]
  by_contra! large
  have ne : C.Nonempty := by
    by_contra e
    rw [not_nonempty_iff_eq_empty.mp e, card_empty, Nat.cast_zero, zero_mul] at large
    exact (Real.exp_pos _).not_ge large
  have big : (10:ℝ)^7 ≤ n := by exact_mod_cast hn
  have np : (0:ℝ) < n := by linarith
  let k := ⌊(n:ℝ)/10^7⌋₊
  let r := k+k
  have kr : (k:ℝ) ≤ (n:ℝ)/10^7 := Nat.floor_le (by positivity)
  have kl : (n:ℝ)/10^7 < k+1 := Nat.lt_floor_add_one _
  have rp : 1 ≤ r := by
    have : 0 < (k:ℝ) := by linarith
    have : 0 < k := by exact_mod_cast this
    unfold r
    omega
  have rr : (r:ℝ) = k + (k:ℝ) := by simp [r]
  let t := (r:ℝ)/n
  have tp : 0 ≤ t := by unfold t; positivity
  have tn : t * n = (r:ℝ) := div_mul_cancel₀ _ np.ne'
  have tu : t ≤ 2/10^7 := (div_le_iff₀ np).mpr (by linarith)
  have tl : t ≤ Real.log 2 := by
    linarith [Real.one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ) < 2)]
  have nn : 0 < Fintype.card (Fin n) := by rw [Fintype.card_fin]; omega
  have tf : t * Fintype.card (Fin n) = (r:ℝ) := by simpa using tn
  have lc := LC_ge ne tp tl
  rw [Fintype.card_fin, tn] at lc
  have half : 2 * Real.exp (-((r:ℝ)/2)) ≤ Real.exp (-d) := by
    have h : (2:ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1:ℝ)]
    apply le_trans (mul_le_mul_of_nonneg_right h (Real.exp_pos _).le)
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    unfold d
    linarith
  have w : Real.exp (-d)^2 ≤ 4 * wcoef C t 0 := by
    have h : Real.exp (-d)/2 ≤ LC C t := by linarith only [lc,half,large]
    linarith only [pow_le_pow_left₀ (by positivity) h 2, wcoef_zero_ge ne t]
  have lo := test_lower C t rp (show Even r from ⟨k,rfl⟩)
  have diag := test_diag hc rp tp tf tu nn
  have off := test_offdiag hc ne rp tp tf tu nn
  rw [Fintype.card_fin] at lo diag off
  have a := absorb (d := d) (u := r * (-(13/25)*2/1000 + 3/2*t)) (by
    unfold d
    linarith [mul_le_mul_of_nonneg_left tu (Nat.cast_nonneg (α := ℝ) r)])
  have b := absorb (d := d) (u := r * (-(13/25) + 1510000*t)) (by
    unfold d
    linarith [mul_le_mul_of_nonneg_left tu (Nat.cast_nonneg (α := ℝ) r)])
  have c := absorb (d := d) (u := d + -(82/100*r)) (by unfold d; linarith)
  have inv : (3/2:ℝ)^n / C.card ≤ Real.exp d := by
    apply (div_le_iff₀ (by exact_mod_cast ne.card_pos : (0:ℝ) < C.card)).mpr
    rw [Real.exp_neg] at large
    have h := mul_le_mul_of_nonneg_left large (Real.exp_pos d).le
    rw [mul_inv_cancel₀ (Real.exp_pos d).ne'] at h
    have g := mul_le_mul_of_nonneg_right h (by positivity : (0:ℝ) ≤ (3/2:ℝ)^n)
    rw [one_mul, mul_assoc (Real.exp d), mul_assoc (C.card:ℝ), ← mul_pow] at g
    norm_num at g
    exact g
  rw [Real.exp_add] at c
  have err := mul_le_mul_of_nonneg_right inv (Real.exp_pos (-(82/100*(r:ℝ)))).le
  have split : (∑ j ∈ range (n+1), (wcoef C t j - dcoef C t j) * Qnode r n j) =
      (∑ j ∈ range (n+1), wcoef C t j * Qnode r n j) -
      ∑ j ∈ range (n+1), dcoef C t j * Qnode r n j := by
    simp only [sub_mul,sum_sub_distrib]
  have diff := (le_abs_self _).trans off
  rw [split] at diff
  linarith only [a,b,c,err,diff,lo,diag,w,pow_pos (Real.exp_pos (-d)) 2]

#print axioms density_gap
end Atlas399

namespace Atlas399

/-- No multiplicative loss beyond this threshold. -/
theorem break_base (n : ℕ) (hn : 4*10^14 ≤ n) (C : Finset (Fin n → Fin 3))
    (hc : ∀ x ∈ C, ∀ y ∈ C, ∀ z ∈ C, x ≠ y → x ≠ z → y ≠ z →
      ∃ i, x i ≠ y i ∧ x i ≠ z i ∧ y i ≠ z i) :
    (C.card : ℝ) < (3/2 * Real.exp (-(10396/10^14 : ℝ)))^n := by
  have h := density_gap n (by omega) C hc
  have big : (4:ℝ)*10^14 ≤ n := by exact_mod_cast hn
  have k := mul_lt_mul_of_pos_left h (by positivity : (0:ℝ) < (3/2:ℝ)^n)
  rw [mul_left_comm, ← mul_pow, show (3/2:ℝ)*(2/3) = 1 by norm_num, one_pow, mul_one] at k
  refine k.trans_le ?_
  rw [mul_pow, ← Real.exp_natCast_mul]
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (by positivity)

theorem base_lt : 3/2 * Real.exp (-(10396/10^14 : ℝ)) < 3/2 := by
  linarith [Real.exp_lt_one_iff.mpr (by norm_num : -(10396/10^14 : ℝ) < 0)]

#print axioms break_base
#print axioms base_lt
end Atlas399
