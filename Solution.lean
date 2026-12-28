/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Apache-2.0. The exact statement is proved by the module-compatible provider composition.
-/
module
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Data.Finset.Max
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring

public import Mathlib.Data.Nat.Prime.Factorial
import FactorialShiftSharp
public import Mathlib.Data.Nat.MaxPrimeFac
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Order.Filter.AtTopBot.Basic

@[expose] public section

open Filter

namespace FactorialSignedShift

/-- The power-sized signed shift window has a uniform greatest-prime-factor
lower bound for every coefficient c strictly below 1−θ. -/
theorem uniform_prime {θ c : ℝ} (hθ : 0 ≤ θ) (hc : 0 < c) (hgap : θ + c < 1) :
    ∀ᶠ n : ℕ in atTop, ∀ r : ℤ, r ≠ 0 →
      (r.natAbs : ℝ) ≤ (n.factorial : ℝ) ^ θ →
      c * (n : ℝ) * Real.log (n : ℝ) <
        (Nat.maxPrimeFac ((n.factorial : ℤ) + r).natAbs : ℝ) := by
  simpa [FactorialShift.shift, ShiftLedger.ℓ] using
    FactorialShift.factorial_uniform_prime_sharp hθ hc hgap


/-- A single threshold works simultaneously for every exponent and gain with
a prescribed positive margin. The input is the pointwise-in-parameters theorem. -/
theorem uniform_margin {P : ℕ → ℤ → ℝ}
    (h : ∀ {θ c : ℝ}, 0 ≤ θ → 0 < c → θ + c < 1 →
      ∀ᶠ n : ℕ in atTop, ∀ r : ℤ, r ≠ 0 →
      (r.natAbs : ℝ) ≤ (n.factorial : ℝ)^θ →
      c*(n : ℝ)*Real.log n < P n r)
    {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ θ c : ℝ, 0 ≤ θ → 0 < c → θ+c ≤ 1-ε →
      ∀ r : ℤ, r ≠ 0 → (r.natAbs : ℝ) ≤ (n.factorial : ℝ)^θ →
      c*(n : ℝ)*Real.log n < P n r := by
  let d := ε/2
  have hd : 0 < d := by unfold d; linarith
  have grid (k : ℕ) : ∀ᶠ n : ℕ in atTop, ∀ θ c : ℝ, θ ≤ k*d →
      0 ≤ θ → 0 < c → θ+c ≤ 1-ε → ∀ r : ℤ, r ≠ 0 →
      (r.natAbs : ℝ) ≤ (n.factorial : ℝ)^θ →
      c*(n : ℝ)*Real.log n < P n r := by
    induction k with
    | zero =>
      by_cases hp : 0 < 1-ε
      · filter_upwards [h (θ := 0) le_rfl hp (by linarith), eventually_ge_atTop 1]
          with n hn hn1 θ c ht ht0 hc hg r hr hR
        have hzero : θ = 0 := by norm_num at ht; linarith
        subst θ
        have hl := Real.log_nonneg (show (1:ℝ) ≤ n by exact_mod_cast hn1)
        exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (by linarith : c ≤ 1-ε) (Nat.cast_nonneg n)) hl)
          (hn r hr hR)
      · filter_upwards with n θ c ht ht0 hc hg
        exfalso
        linarith
    | succ k ih =>
      let C : ℝ := 1-ε-k*d
      have step : ∀ᶠ n : ℕ in atTop, 0 < C → ∀ r : ℤ, r ≠ 0 →
          (r.natAbs : ℝ) ≤ (n.factorial : ℝ)^(((k:ℝ)+1)*d) →
          C*(n : ℝ)*Real.log n < P n r := by
        by_cases hp : 0 < C
        · filter_upwards [h (θ := ((k:ℝ)+1)*d) (by positivity) hp
            (by unfold C d; linarith)] with n hn _
          exact hn
        · filter_upwards with n hpos
          exact (hp hpos).elim
      filter_upwards [ih, step, eventually_ge_atTop 1] with n hn hs hn1 θ c ht ht0 hc hg r hr hR
      by_cases hb : θ ≤ k*d
      · exact hn θ c hb ht0 hc hg r hr hR
      have hC : c ≤ C := by unfold C; linarith
      have hl := Real.log_nonneg (show (1:ℝ) ≤ n by exact_mod_cast hn1)
      push_cast at ht
      exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hC (Nat.cast_nonneg n)) hl)
        (hs (hc.trans_le hC) r hr (hR.trans (Real.rpow_le_rpow_of_exponent_le
          (by exact_mod_cast Nat.factorial_pos n : (1:ℝ) ≤ n.factorial) ht)))
  obtain ⟨k,hk⟩ := exists_nat_gt (1/d)
  filter_upwards [grid k] with n hn θ c ht hc hg
  exact hn θ c (by linarith [(div_lt_iff₀ hd).mp hk]) ht hc hg
#print axioms uniform_margin
theorem common_cutoff {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ θ c : ℝ, 0 ≤ θ → 0 < c → θ+c ≤ 1-ε →
      ∀ r : ℤ, r ≠ 0 → (r.natAbs : ℝ) ≤ (n.factorial : ℝ)^θ →
      c * (n : ℝ) * Real.log (n : ℝ) <
        (Nat.maxPrimeFac ((n.factorial : ℤ) + r).natAbs : ℝ) :=
  uniform_margin (P := fun n r => (Nat.maxPrimeFac ((n.factorial : ℤ) + r).natAbs : ℝ))
    (fun {_ _} ht hc hg => uniform_prime ht hc hg) he
#print axioms common_cutoff

end FactorialSignedShift

#print axioms FactorialSignedShift.uniform_prime

noncomputable section
open Filter
open scoped Topology
namespace FactorialSignedShift

/-- Exact conclusion of common_cutoff at c9528622, without any additional analytic inputs. -/
def UniformInput : Prop := ∀ {ε : ℝ}, 0 < ε →
    ∀ᶠ n : ℕ in atTop, ∀ θ c : ℝ, 0 ≤ θ → 0 < c → θ+c ≤ 1-ε →
      ∀ r : ℤ, r ≠ 0 → (r.natAbs : ℝ) ≤ (n.factorial : ℝ)^θ →
      c * (n : ℝ) * Real.log (n : ℝ) <
        (Nat.maxPrimeFac ((n.factorial : ℤ) + r).natAbs : ℝ)

def cost (n : ℕ) (r : ℤ) : ℝ :=
  (Nat.maxPrimeFac ((n.factorial : ℤ) + r).natAbs : ℝ) + Real.log (r.natAbs : ℝ)

def optimum (n : ℕ) := sInf {y : ℝ | ∃ r : ℤ, r ≠ 0 ∧ (n.factorial:ℤ)+r ≠ 0 ∧ cost n r = y}

lemma nonneg (n : ℕ) (r : ℤ) (hr : r ≠ 0) : 0 ≤ cost n r := by
  have hp := Int.natAbs_pos.mpr hr
  exact add_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by exact_mod_cast hp))

lemma grow : Tendsto (fun n : ℕ => Real.log (n.factorial:ℝ)) atTop atTop := by
  apply Real.tendsto_log_atTop.comp
  apply tendsto_natCast_atTop_atTop.comp
  exact tendsto_atTop_mono Nat.self_le_factorial tendsto_id

theorem all_shifts (h : UniformInput) {δ : ℝ} (hd : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, ∀ r : ℤ, r ≠ 0 →
      (1-δ)*Real.log (n.factorial:ℝ) < cost n r := by
  filter_upwards [h (show 0 < δ/2 by linarith),grow.eventually (eventually_gt_atTop 0)]
    with n hh hL r hr
  let L := Real.log (n.factorial:ℝ)
  let x := Real.log (r.natAbs:ℝ)
  change 0 < L at hL
  have hrp := Int.natAbs_pos.mpr hr
  have hx : 0 ≤ x := Real.log_nonneg (by exact_mod_cast hrp)
  have hfac : (0:ℝ) < n.factorial := Nat.cast_pos.mpr (Nat.factorial_pos n)
  have hbound : L ≤ (n:ℝ)*Real.log n := by
    have hu := Real.log_le_log hfac
      (show (n.factorial:ℝ) ≤ (n:ℝ)^n by exact_mod_cast Nat.factorial_le_pow n)
    rw [Real.log_pow] at hu
    exact hu
  let θ := x/L
  let c := 1-δ/2-θ
  have he : θ*L = x := div_mul_cancel₀ _ hL.ne'
  have hp : 0 < δ*L := mul_pos hd hL
  unfold cost
  by_cases hc : 0 < c
  · have hw : (r.natAbs:ℝ) ≤ (n.factorial:ℝ)^θ := by
      rw [Real.rpow_def_of_pos hfac, mul_comm,he]
      exact (Real.exp_log (by exact_mod_cast hrp : (0:ℝ) < r.natAbs)).symm.le
    have hs := hh θ c (div_nonneg hx hL.le) hc (by unfold c; linarith) r hr hw
    have hb := mul_le_mul_of_nonneg_left hbound hc.le
    have he' : c*L = (1-δ/2)*L - x := by unfold c; rw [sub_mul,he]
    change (1-δ)*L < _ + x
    linarith
  · have ht : 1-δ/2 ≤ θ := by unfold c at hc; linarith
    have hu := mul_le_mul_of_nonneg_right ht hL.le
    change (1-δ)*L < _ + x
    linarith [Nat.cast_nonneg (α:=ℝ) (Nat.maxPrimeFac ((n.factorial : ℤ)+r).natAbs)]

theorem optimum_upper (n : ℕ) (hn : 2 ≤ n) :
    optimum n ≤ 1 + Real.log (n.factorial:ℝ) := by
  let r : ℤ := 1 - n.factorial
  have hf : 2 ≤ n.factorial := hn.trans (Nat.self_le_factorial n)
  have hr : r ≠ 0 := by unfold r; omega
  have hbound : BddBelow {y : ℝ | ∃ r : ℤ, r ≠ 0 ∧ (n.factorial:ℤ)+r ≠ 0 ∧ cost n r = y} := by
    refine ⟨0,?_⟩
    rintro _ ⟨z,hz,_,rfl⟩
    exact nonneg n z hz
  refine (csInf_le hbound (show cost n r ∈ _ from ⟨r,hr,by unfold r; omega,rfl⟩)).trans ?_
  unfold cost
  have he : (n.factorial:ℤ)+r = 1 := by unfold r; omega
  rw [he]
  have h1 : Nat.maxPrimeFac (1:ℤ).natAbs = 1 := Nat.maxPrimeFac_one
  rw [h1,Nat.cast_one]
  exact add_le_add le_rfl (Real.log_le_log (Nat.cast_pos.mpr (Int.natAbs_pos.mpr hr))
    (by exact_mod_cast (show r.natAbs ≤ n.factorial by unfold r; omega)))

theorem optimum_limit (h : UniformInput) :
    Tendsto (fun n : ℕ => optimum n / Real.log (n.factorial:ℝ)) atTop (𝓝 1) := by
  apply tendsto_order.mpr
  constructor
  · intro a ha
    filter_upwards [all_shifts h (show 0 < (1-a)/2 by linarith),
      grow.eventually (eventually_gt_atTop 0)] with n hn hp
    have hl : (1-(1-a)/2)*Real.log (n.factorial:ℝ) ≤ optimum n := by
      apply le_csInf
      · exact ⟨cost n 1,1,one_ne_zero,by omega,rfl⟩
      · rintro _ ⟨r,hr,_,rfl⟩
        exact (hn r hr).le
    rw [lt_div_iff₀ hp]
    exact (mul_lt_mul_of_pos_right (by linarith) hp).trans_le hl
  · intro a ha
    filter_upwards [eventually_ge_atTop 2,grow.eventually (eventually_gt_atTop (1/(a-1))),
      grow.eventually (eventually_gt_atTop 0)] with n hn hl hp
    rw [div_lt_iff₀ hp]
    linarith [optimum_upper n hn,(div_lt_iff₀ (by linarith : 0 < a-1)).mp hl]

theorem attained (n : ℕ) (hn : 2 ≤ n) :
    ∃ r : ℤ, r ≠ 0 ∧ r.natAbs < n.factorial ∧ cost n r = optimum n := by
  let L : ℤ := n.factorial
  have hl : 2 ≤ L := by unfold L; exact_mod_cast hn.trans (Nat.self_le_factorial n)
  let S := (Finset.Icc (-L+1) (L-1)).erase 0
  have hs : 1-L ∈ S := Finset.mem_erase.mpr ⟨by omega,Finset.mem_Icc.mpr (by omega)⟩
  obtain ⟨r,hr,hm⟩ := Finset.exists_min_image S (cost n) ⟨1-L,hs⟩
  obtain ⟨hz,hh⟩ := Finset.mem_erase.mp hr
  have hrr := Finset.mem_Icc.mp hh
  have hlt : r.natAbs < n.factorial := by unfold L at *; omega
  have hlow : cost n (1-L) < 1 + Real.log (n.factorial:ℝ) := by
    unfold cost
    rw [show (n.factorial:ℤ)+(1-L)=1 by unfold L;omega,
      show (1:ℤ).natAbs.maxPrimeFac = 1 from Nat.maxPrimeFac_one,Nat.cast_one]
    have ht : (1-L).natAbs < n.factorial := by unfold L at *; omega
    have hp : 0 < (1-L).natAbs := by omega
    linarith [Real.log_lt_log (Nat.cast_pos.mpr hp : (0:ℝ) < (1-L).natAbs) (show ((1-L).natAbs:ℝ) < n.factorial by exact_mod_cast ht)]
  have hmin (z : ℤ) (hz : z ≠ 0) (hgood : (n.factorial:ℤ)+z ≠ 0) : cost n r ≤ cost n z := by
    by_cases hmem : z ∈ S
    · exact hm z hmem
    have hlz : n.factorial ≤ z.natAbs := by
      by_contra! he
      apply hmem
      unfold L at *
      exact Finset.mem_erase.mpr ⟨hz,Finset.mem_Icc.mpr (by omega)⟩
    apply le_trans ((hm _ hs).trans hlow.le)
    have h1 := Nat.one_le_maxPrimeFac_iff.mpr (Int.natAbs_pos.mpr hgood)
    unfold cost
    exact add_le_add (by exact_mod_cast h1) (Real.log_le_log (Nat.cast_pos.mpr (Nat.factorial_pos n)) (by exact_mod_cast hlz))
  have hgood : (n.factorial:ℤ)+r ≠ 0 := by omega
  refine ⟨r,hz,hlt,le_antisymm ?_ ?_⟩
  · apply le_csInf
    · exact ⟨cost n r,r,hz,hgood,rfl⟩
    · rintro _ ⟨z,hz,hg,rfl⟩
      exact hmin z hz hg
  · unfold optimum
    apply csInf_le
    · refine ⟨0,?_⟩
      rintro _ ⟨z,hz,_,rfl⟩
      exact nonneg n z hz
    · exact ⟨r,hz,hgood,rfl⟩
#print axioms attained
#print axioms all_shifts
#print axioms optimum_limit
end FactorialSignedShift

namespace FactorialSignedShift
theorem signed_min_limit :
    Tendsto (fun n : ℕ => optimum n / Real.log (n.factorial:ℝ)) atTop (𝓝 1) :=
  optimum_limit (fun {_} he => common_cutoff he)
#print axioms signed_min_limit
end FactorialSignedShift

end
