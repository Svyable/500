/-
Copyright 2026 The Formal Conjectures Authors (the threshold definitions).
Copyright 2026 Sven Hardy Benson (new bound).
SPDX-License-Identifier: Apache-2.0
The threshold definitions are from FormalConjectures/ErdosProblems/539.lean.
-/
module
public import VariableWidth

@[expose] public section

open scoped Finset

namespace Erdos539

/-- The Formal Conjectures definition, with nonnegative integers and literal natural-number division. -/
def IsCofactorLowerBound (n m : ℕ) : Prop := ∀ A : Finset ℕ, #A = n →
  m ≤ #((A ×ˢ A).image fun (a, b) ↦ a / a.gcd b)

/-- The same cofactor threshold as Formal Conjectures, including zero. -/
noncomputable def cofactorThreshold (n : ℕ) : ℕ :=
  sSup {m | IsCofactorLowerBound n m}

/-- An explicit eventual upper bound, not a resolution of the multiplicative-order problem. -/
theorem upper_76478_explicit (n : ℕ) (hn : ⌈Real.exp 25000000000000⌉₊ ≤ n) :
    (cofactorThreshold n : ℝ) ≤ Real.sqrt n * Real.exp ((76478/100000:ℝ)*Real.sqrt (Real.log n)) := by
  exact Erdos539Upper.erdos539_sqrtlog_upper_76478_cutoff n hn


theorem upper_band (n s : ℕ) (hn : ⌈Real.exp 25000000000000⌉₊ ≤ n)
    (hl : 208/100 * (2:ℝ)^s ≤ Real.sqrt (Real.log n))
    (hh : Real.sqrt (Real.log n) < 4 * (2:ℝ)^s) :
    (cofactorThreshold n : ℝ) ≤ Real.sqrt n * Real.exp ((75999/100000:ℝ)*Real.sqrt (Real.log n)) := by
  have hp : 0 < (2:ℝ)^s := by positivity
  apply Erdos539Upper.upper_at_depth n hn s _ (by linarith) (by linarith)
  intro L t u hu ht he htR
  exact Erdos539Upper.scalar_band hu (by rw [ht, he]; exact hl) (by rw [ht, he]; exact hh) htR

theorem upper_center (n s : ℕ) (hn : ⌈Real.exp 25000000000000⌉₊ ≤ n)
    (hl : 278/100 * (2:ℝ)^s ≤ Real.sqrt (Real.log n))
    (hh : Real.sqrt (Real.log n) < 3 * (2:ℝ)^s) :
    (cofactorThreshold n : ℝ) ≤ Real.sqrt n * Real.exp ((722/1000:ℝ)*Real.sqrt (Real.log n)) := by
  have hp : 0 < (2:ℝ)^s := by positivity
  apply Erdos539Upper.upper_at_depth n hn s _ (by linarith) (by linarith)
  intro L t u hu ht he htR
  exact Erdos539Upper.scalar_center hu (by rw [ht, he]; exact hl) (by rw [ht, he]; exact hh) htR


/-- A whole interval [m,m²] lies in the wider band. A nested interval
[m,2m] has the smaller constant. -/
theorem recurring (B : ℕ) : ∃ m : ℕ, B < m ∧
    (∀ n : ℕ, m ≤ n → n ≤ m^2 →
      (cofactorThreshold n : ℝ) ≤ Real.sqrt n * Real.exp ((75999/100000:ℝ)*Real.sqrt (Real.log n))) ∧
    (∀ n : ℕ, m ≤ n → n ≤ 2*m →
      (cofactorThreshold n : ℝ) ≤ Real.sqrt n * Real.exp ((722/1000:ℝ)*Real.sqrt (Real.log n))) := by
  obtain ⟨s,hs⟩ := pow_unbounded_of_one_lt ((B:ℝ) + 5000000) (show (1:ℝ) < 2 by norm_num)
  set t := (2:ℝ)^s
  have hb : (B:ℝ) + 5000000 < t := hs
  have hB := Nat.cast_nonneg (α := ℝ) B
  have ht : 5000000 < t := by linarith
  have ht2 : 25000000000000 < t^2 := by nlinarith
  let L := 39/5 * t^2
  set m := ⌈Real.exp L⌉₊
  have hm : Real.exp L ≤ (m:ℝ) := Nat.le_ceil _
  have hL : 25000000000000 ≤ L := by unfold L; linarith
  have hlarge : ⌈Real.exp 25000000000000⌉₊ ≤ m :=
    Nat.ceil_le.mpr ((Real.exp_le_exp.mpr hL).trans hm)
  have hm0 : (0:ℝ) < m := (Real.exp_pos _).trans_le hm
  have hm1 : (1:ℝ) ≤ Real.exp L := Real.one_le_exp_iff.mpr (by linarith)
  have hmU : Real.log m ≤ L + 1 := by
    apply (Real.log_le_iff_le_exp hm0).mpr
    rw [Real.exp_add]
    have h := Nat.ceil_lt_add_one (Real.exp_pos L).le
    change (m:ℝ) < _ at h
    nlinarith [Real.exp_one_gt_two]
  have lower (n : ℕ) (hn : m ≤ n) : 278/100 * t ≤ Real.sqrt (Real.log n) := by
    have hn' : (m:ℝ) ≤ n := by exact_mod_cast hn
    have hl := (Real.le_log_iff_exp_le (hm0.trans_le hn')).mpr (hm.trans hn')
    have hr := Real.sq_sqrt (show 0 ≤ Real.log n by linarith)
    have hz := Real.sqrt_nonneg (Real.log n)
    unfold L at hl
    nlinarith
  refine ⟨m,?_,?_,?_⟩
  · have ht' : t < L := by unfold L; nlinarith
    have h : (B:ℝ) < m := by linarith [Real.add_one_le_exp L]
    exact_mod_cast h
  · intro n hn hn'
    have hl := lower n hn
    apply upper_band n s (hlarge.trans hn) (by change 208/100*t ≤ _; linarith)
    have hmn : (m:ℝ) ≤ n := by exact_mod_cast hn
    have hn2 : (n:ℝ) ≤ (m:ℝ)^2 := by exact_mod_cast hn'
    have hu := Real.log_le_log (hm0.trans_le hmn) hn2
    rw [Real.log_pow] at hu
    norm_num at hu
    change _ < 4*t
    apply (Real.sqrt_lt (Real.log_nonneg (hm1.trans (hm.trans hmn))) (by linarith)).mpr
    unfold L at hmU
    nlinarith
  · intro n hn hn'
    have hl := lower n hn
    apply upper_center n s (hlarge.trans hn) hl
    have hmn : (m:ℝ) ≤ n := by exact_mod_cast hn
    have hn2 : (n:ℝ) ≤ 2*(m:ℝ) := by exact_mod_cast hn'
    have hu := Real.log_le_log (hm0.trans_le hmn) hn2
    rw [Real.log_mul (by norm_num) hm0.ne'] at hu
    change _ < 3*t
    apply (Real.sqrt_lt (Real.log_nonneg (hm1.trans (hm.trans hmn))) (by linarith)).mpr
    unfold L at hmU
    nlinarith [Real.log_two_lt_d9]
#print axioms recurring

end Erdos539
#print axioms Erdos539.upper_76478_explicit
#print axioms Erdos539.upper_band
#print axioms Erdos539.upper_center
