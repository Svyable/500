/-
Copyright 2026 Sven Hardy Benson
Licensed under the Apache License, Version 2.0.
Universal series: first root and positive slope of the actual normalized
terminal branch, without importing an external Bessel ODE.
-/
module
public import UniversalProfile
public import VolterraCertificate

@[expose] public section
set_option autoImplicit false
set_option warningAsError true

namespace Svyable.AgingSpring

open Set Filter NormedSpace
open scoped Topology

noncomputable def uTerm (x : ℝ) (n : Nat) : ℝ :=
  (-1:ℝ)^n*x^n/(n.factorial:ℝ)^2

noncomputable def uTailMag (x : ℝ) (n : Nat) : ℝ :=
  x^(n+1)/((n+1).factorial:ℝ)^2

noncomputable def uDerivMag (x : ℝ) (n : Nat) : ℝ :=
  x^n/((n.factorial:ℝ)*((n+1).factorial:ℝ))

theorem factorial_ge_one (n : Nat) : 1 ≤ (n.factorial : ℝ) := by
  have h : 1 ≤ n.factorial := Nat.factorial_pos n
  exact_mod_cast h

theorem uTerm_summable (x : ℝ) : Summable (uTerm x) := by
  apply Summable.of_norm_bounded (factorial_series |x|).summable
  intro n
  simp only [uTerm,Real.norm_eq_abs,abs_div,abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul,
    abs_of_nonneg (show 0 ≤ (n.factorial:ℝ) by positivity)]
  exact div_le_div_of_nonneg_left (pow_nonneg (abs_nonneg _) _)
    (by positivity) (by nlinarith [factorial_ge_one n])

theorem uTailMag_summable {x : ℝ} (hx : 0 ≤ x) : Summable (uTailMag x) := by
  have hs : Summable (fun n : Nat => x^(n+1)/((n+1).factorial:ℝ)) :=
    (summable_nat_add_iff 1).mpr (factorial_series x).summable
  refine Summable.of_nonneg_of_le (fun n => by unfold uTailMag; positivity) ?_ hs
  intro n
  exact div_le_div_of_nonneg_left (pow_nonneg hx _)
    (by positivity) (by nlinarith [factorial_ge_one (n+1)])

theorem uDerivMag_summable {x : ℝ} (hx : 0 ≤ x) : Summable (uDerivMag x) := by
  refine Summable.of_nonneg_of_le (fun n => by unfold uDerivMag; positivity) ?_
    (factorial_series x).summable
  intro n
  exact div_le_div_of_nonneg_left (pow_nonneg hx _)
    (by positivity) (by nlinarith [factorial_ge_one (n+1), factorial_ge_one n])

theorem uTailMag_antitone {x : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 3/2) :
    Antitone (uTailMag x) := by
  apply antitone_nat_of_succ_le
  intro n
  have he : uTailMag x (n+1) = uTailMag x n * x / ((n+2:Nat):ℝ)^2 := by
    unfold uTailMag
    rw [Nat.factorial_succ, Nat.cast_mul,pow_succ x (n+1)]
    field_simp
  rw [he]
  apply (div_le_iff₀ (by positivity)).mpr
  have hz : 0 ≤ uTailMag x n := by unfold uTailMag; positivity
  have hle : x ≤ ((n+2:Nat):ℝ)^2 := by
    push_cast
    nlinarith [show 0 ≤ (n:ℝ) by positivity]
  exact mul_le_mul_of_nonneg_left hle hz

theorem uDerivMag_antitone {x : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 3/2) :
    Antitone (uDerivMag x) := by
  apply antitone_nat_of_succ_le
  intro n
  have he : uDerivMag x (n+1) = uDerivMag x n * x /
      (((n+1:Nat):ℝ)*((n+2:Nat):ℝ)) := by
    unfold uDerivMag
    rw [Nat.factorial_succ (n+1), Nat.factorial_succ n, Nat.cast_mul,
      Nat.cast_mul,pow_succ x n]
    field_simp
    push_cast
    ring
  rw [he]
  apply (div_le_iff₀ (by positivity)).mpr
  have hz : 0 ≤ uDerivMag x n := by unfold uDerivMag; positivity
  have hle : x ≤ ((n+1:Nat):ℝ)*((n+2:Nat):ℝ) := by
    push_cast
    nlinarith [show 0 ≤ (n:ℝ) by positivity]
  exact mul_le_mul_of_nonneg_left hle hz

theorem universalSeries_tail (x : ℝ) :
    universalSeries x = 1 - ∑' n : Nat, (-1:ℝ)^n*uTailMag x n := by
  have h := (uTerm_summable x).sum_add_tsum_nat_add 1
  rw [Finset.sum_range_one] at h
  change uTerm x 0 + (∑' n, uTerm x (n+1)) = universalSeries x at h
  have he (n : Nat) : uTerm x (n+1) = -((-1:ℝ)^n*uTailMag x n) := by
    unfold uTerm uTailMag
    rw [pow_succ]
    ring
  have hz : uTerm x 0 = 1 := by simp [uTerm]
  rw [hz] at h
  simp_rw [he,tsum_neg] at h
  linarith

/-- Actual positive left endpoint and negative right endpoint of the
universal first zero. These are exact alternating-block bounds. -/
theorem universalSeries_one_pos : (2/9:ℝ) ≤ universalSeries 1 := by
  have hsum := (uTailMag_summable (x:=1) zero_le_one).tendsto_alternating_series_tsum
  have h := (uTailMag_antitone (x:=1) zero_le_one (by norm_num)).tendsto_le_alternating_series hsum 1
  rw [universalSeries_tail]
  norm_num [uTailMag,Finset.sum_range_succ,Nat.factorial] at h ⊢
  linarith

theorem universalSeries_three_halves_neg : universalSeries (3/2) ≤ (-23/1024:ℝ) := by
  have hsum := (uTailMag_summable (x:=3/2) (by norm_num)).tendsto_alternating_series_tsum
  have h := (uTailMag_antitone (x:=3/2) (by norm_num) le_rfl).alternating_series_le_tendsto hsum 2
  rw [universalSeries_tail]
  norm_num [uTailMag,Finset.sum_range_succ,Nat.factorial] at h ⊢
  linarith

/-- Differentiation of the actual power series on (-2,2), with a
uniform factorial majorant for the derivative series. -/
theorem universalSeries_hasDerivAt {x : ℝ} (hx : x ∈ Ioo (-2:ℝ) 2) :
    HasDerivAt universalSeries (-(∑' n : Nat, (-1:ℝ)^n*uDerivMag x n)) x := by
  let g : Nat → ℝ → ℝ := fun n y => uTerm y (n+1)
  let gd : Nat → ℝ → ℝ := fun n y => -((-1:ℝ)^n*uDerivMag y n)
  let B : Nat → ℝ := fun n => 2^n/(n.factorial:ℝ)
  have hder (n : Nat) (y : ℝ) : HasDerivAt (g n) (gd n y) y := by
    have h := (((hasDerivAt_id y).pow (n+1)).const_mul ((-1:ℝ)^(n+1))).div_const
      (((n+1).factorial:ℝ)^2)
    convert h using 1
    · rfl
    · dsimp only [gd,uDerivMag]
      rw [pow_succ (-1:ℝ),Nat.factorial_succ,Nat.cast_mul]
      simp only [Nat.add_sub_cancel,id_eq,Nat.cast_succ,mul_one]
      field_simp
  have hbound (n : Nat) (y : ℝ) (hy : y ∈ Ioo (-2:ℝ) 2) : ‖gd n y‖ ≤ B n := by
    have hy' : |y| ≤ 2 := abs_le.mpr ⟨hy.1.le,hy.2.le⟩
    dsimp only [gd,uDerivMag,B]
    simp only [Real.norm_eq_abs,abs_neg,abs_mul,abs_div,abs_pow,abs_one,one_pow,
      one_mul,abs_of_nonneg (show 0 ≤ (n.factorial:ℝ) by positivity),
      abs_of_nonneg (show 0 ≤ ((n+1).factorial:ℝ) by positivity)]
    calc
      _ ≤ 2^n/((n.factorial:ℝ)*((n+1).factorial:ℝ)) :=
        div_le_div_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) hy' _) (by positivity)
      _ ≤ _ := div_le_div_of_nonneg_left (by positivity) (by positivity)
        (by nlinarith [factorial_ge_one n,factorial_ge_one (n+1)])
  have hs0 : Summable (fun n => g n 0) := by
    exact (summable_nat_add_iff 1).mpr (uTerm_summable 0)
  have hs := hasDerivAt_tsum_of_isPreconnected (factorial_series 2).summable
    isOpen_Ioo isPreconnected_Ioo
    (fun n y _ => hder n y) hbound (show (0:ℝ) ∈ Ioo (-2:ℝ) 2 by norm_num) hs0 hx
  have he : universalSeries = fun y => 1 + ∑' n, g n y := by
    funext y
    have h := (uTerm_summable y).sum_add_tsum_nat_add 1
    rw [Finset.sum_range_one] at h
    change uTerm y 0 + (∑' n, uTerm y (n+1)) = universalSeries y at h
    simpa [g,uTerm] using h.symm
  rw [he]
  have hd := hs.const_add 1
  change HasDerivAt (fun y => 1 + ∑' n, g n y) (∑' n, gd n x) x at hd
  simpa only [gd,tsum_neg] using hd

theorem universalSeries_deriv_bound {x : ℝ} (hx : x ∈ Icc 0 (3/2)) :
    deriv universalSeries x ≤ -1/4 := by
  have h := (uDerivMag_antitone hx.1 hx.2).alternating_series_le_tendsto
    (uDerivMag_summable hx.1).tendsto_alternating_series_tsum 1
  rw [(universalSeries_hasDerivAt (show x ∈ Ioo (-2:ℝ) 2 from
    ⟨by linarith [hx.1],by linarith [hx.2]⟩)).deriv]
  norm_num [uDerivMag,Finset.sum_range_succ,Nat.factorial] at h ⊢
  linarith [hx.2]

theorem universalSeries_strictAnti : StrictAntiOn universalSeries (Icc 0 (3/2)) := by
  apply strictAntiOn_of_deriv_neg (convex_Icc _ _)
  · intro x hx
    exact (universalSeries_hasDerivAt
      ⟨by linarith [hx.1],by linarith [hx.2]⟩).continuousAt.continuousWithinAt
  · rw [interior_Icc]
    intro x hx
    exact lt_of_le_of_lt (universalSeries_deriv_bound ⟨hx.1.le,hx.2.le⟩) (by norm_num)

/-- Exact unique first zero on [0,3/2], with simplicity certified by
the negative derivative bound. -/
theorem universal_first_zero :
    ∃ x ∈ Ioo (1:ℝ) (3/2), universalSeries x = 0 ∧ deriv universalSeries x ≤ -1/4 ∧
      (∀ y ∈ Icc 0 (3/2), universalSeries y = 0 → y=x) ∧
      ∀ y ∈ Ico 0 x, 0 < universalSeries y := by
  have hcont : ContinuousOn universalSeries (Icc 1 (3/2)) := by
    intro x hx
    exact (universalSeries_hasDerivAt
      ⟨by linarith [hx.1],by linarith [hx.2]⟩).continuousAt.continuousWithinAt
  obtain ⟨x,hx,hz⟩ := intermediate_value_Icc' (by norm_num : (1:ℝ)≤3/2) hcont
    (show 0 ∈ Icc (universalSeries (3/2)) (universalSeries 1) from
      ⟨by linarith [universalSeries_three_halves_neg],by linarith [universalSeries_one_pos]⟩)
  have hx1 : 1 < x := lt_of_le_of_ne hx.1 (by
    intro he
    rw [← he] at hz
    linarith [universalSeries_one_pos])
  have hx2 : x < 3/2 := lt_of_le_of_ne hx.2 (by
    intro he
    rw [he] at hz
    linarith [universalSeries_three_halves_neg])
  have hx0 : x ∈ Icc 0 (3/2) := ⟨by linarith,hx.2⟩
  refine ⟨x,⟨hx1,hx2⟩,hz,universalSeries_deriv_bound hx0,?_,?_⟩
  · intro y hy hyz
    rcases lt_trichotomy y x with h | h | h
    · have hh := universalSeries_strictAnti hy hx0 h
      linarith
    · exact h
    · have hh := universalSeries_strictAnti hx0 hy h
      linarith
  · intro y hy
    have hh := universalSeries_strictAnti
      (show y ∈ Icc 0 (3/2) from ⟨hy.1,hy.2.le.trans hx.2⟩) hx0 hy.2
    linarith

/-- Actual normalized terminal branch, with a simple LAST zero. In the
traditional Bessel coordinate j=2√x this gives 2<j<√6. No special-function
ODE or root theorem is imported. -/
theorem universal_last_zero :
    ∃ x ∈ Ioo (1:ℝ) (3/2), ∃ u : ℝ, u = -Real.log (4*x)/2 ∧
      terminalSolution universalQ u = 0 ∧
      terminalVelocity universalQ u ≥ x/2 ∧
      ∀ t > u, 0 < terminalSolution universalQ t := by
  obtain ⟨x,hx,hzero,hder,_,hpos⟩ := universal_first_zero
  let u := -Real.log (4*x)/2
  have hxpos : 0 < x := zero_lt_one.trans hx.1
  have hscale : Real.exp (-2*u)/4 = x := by
    dsimp only [u]
    rw [show -2*(-Real.log (4*x)/2) = Real.log (4*x) by ring,
      Real.exp_log (by positivity : 0<4*x)]
    ring
  have hsol : terminalSolution universalQ u = 0 := by
    rw [universal_terminal_series,hscale,hzero]
  have hder' := universalSeries_hasDerivAt
    (show x ∈ Ioo (-2:ℝ) 2 from ⟨by linarith [hx.1],by linarith [hx.2]⟩)
  have hinner : HasDerivAt (fun t : ℝ => Real.exp (-2*t)/4) (-2*x) u := by
    convert (((hasDerivAt_id u).const_mul (-2:ℝ)).exp).div_const 4 using 1
    · rfl
    · simp only [id_eq,mul_one]
      linarith [hscale]
  have hfun : terminalSolution universalQ = fun t => universalSeries (Real.exp (-2*t)/4) :=
    funext universal_terminal_series
  have hcomp : HasDerivAt (terminalSolution universalQ) (deriv universalSeries x * (-2*x)) u := by
    rw [hfun]
    have hd : HasDerivAt universalSeries (deriv universalSeries x) x := hder'.deriv.symm ▸ hder'
    have hc := hd.scomp_of_eq u hinner hscale.symm
    simpa only [Function.comp_def,smul_eq_mul,mul_comm] using hc
  have hode := (terminalSolution_ode (Q:=universalQ)
    (by unfold universalQ; fun_prop) (universal_moment_integrable u) u).1
  have hv := hode.unique hcomp
  refine ⟨x,hx,u,rfl,hsol,?_,?_⟩
  · rw [hv]
    nlinarith [mul_nonneg (show 0 ≤ -1/4-deriv universalSeries x by linarith) hxpos.le]
  · intro t ht
    rw [universal_terminal_series]
    apply hpos
    constructor
    · positivity
    · rw [← hscale]
      exact div_lt_div_of_pos_right (Real.exp_lt_exp.mpr (by linarith)) (by norm_num)

#print axioms universalSeries_one_pos
#print axioms universalSeries_three_halves_neg
#print axioms universalSeries_hasDerivAt
#print axioms universalSeries_deriv_bound
#print axioms universal_first_zero
#print axioms universal_last_zero

end Svyable.AgingSpring
