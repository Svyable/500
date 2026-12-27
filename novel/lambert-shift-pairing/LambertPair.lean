/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the repository LICENSE.
Authors: Sven Hardy Benson
-/
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Tactic

/-!
# Exact signed Lambert pole pairing

Inspired by the partial-fraction kernel in C. M. Hong, "Erdős Problem 250:
A Short, Lean-Verified Proof by Partial Fractions", Hexagon 2612.08113v1
(December 26, 2026, CC BY 4.0), with the earlier irrationality theorem of
D. Duverney (C. R. Acad. Sci. Paris, 1995) and the construction in
W. Zudilin (Sb. Math., 2002, §7). This is an independent implementation;
the archived source of Hong's proof was not imported.

The summation index starts at physical k=1, represented by n+1.
Arbitrary finite rational signed filters produce one Lambert coefficient
and an explicit rational boundary term. Irrationality of the underlying
Lambert value is a named hypothesis of the final classification, not a
new formalization of Duverney's theorem.
-/

open Finset
open scoped BigOperators

namespace LambertPair

/-- Simple shifted reciprocal pole, indexed starting at physical n+1. -/
def pole {K : Type*} [Field K] (b : K) (n : ℕ) : K :=
  (b^(n+1)-1)⁻¹

/-- The unshifted Lambert summand. -/
def term {K : Type*} [Field K] (b : K) (n : ℕ) : K :=
  b^(n+1)*(pole b n)^2

/-- Mixed shifted reciprocal product. -/
def kernel {K : Type*} [Field K] (b : K) (i j n : ℕ) : K :=
  b^(n+1)*pole b (n+i)*pole b (n+j)

/-- The Lambert value in the real numbers. -/
noncomputable def lambert (b : ℝ) : ℝ := ∑' n, term b n

/-- Coefficient of the Lambert value in a single mixed kernel. -/
def diagonal {K : Type*} [Field K] (b : K) (i j : ℕ) : K :=
  if i=j then (b^i)⁻¹ else 0

/-- Explicit finite boundary correction, rational whenever b is rational. -/
def correction {K : Type*} [Field K] (b : K) (i j : ℕ) : K :=
  if i=j then -(b^i)⁻¹ * ∑ n ∈ range i, term b n
  else (b^j-b^i)⁻¹ * ((∑ n ∈ range j, pole b n) - ∑ n ∈ range i, pole b n)

private theorem power_lower {b : ℝ} (hb : 1 < b) (n : ℕ) : 1 ≤ b^n :=
  one_le_pow₀ hb.le

private theorem den_pos {b : ℝ} (hb : 1 < b) (n : ℕ) : 0 < b^(n+1)-1 := by
  have hp := power_lower hb n
  have h : b ≤ b^(n+1) := by rw [pow_succ]; nlinarith
  linarith

/-- Both real pole factors and their Lambert squares have genuine convergent
series for any real base above one. -/
theorem summable_pole {b : ℝ} (hb : 1 < b) : Summable (pole b) := by
  have hb0 : 0 < b := by linarith
  have hinv : b⁻¹ < 1 := by
    simpa [one_div] using (one_div_lt_one_div_of_lt (by norm_num : (0:ℝ)<1) hb)
  have hgeo := (summable_geometric_of_lt_one (inv_nonneg.mpr hb0.le) hinv).mul_left (b-1)⁻¹
  refine Summable.of_nonneg_of_le (fun n => inv_nonneg.mpr (den_pos hb n).le) ?_ hgeo
  intro n
  have hp := power_lower hb n
  have hden : (b-1)*b^n ≤ b^(n+1)-1 := by rw [pow_succ]; nlinarith
  have hpos : 0 < (b-1)*b^n := by positivity
  have hle := one_div_le_one_div_of_le hpos hden
  simpa [pole, one_div, mul_inv_rev, inv_pow, mul_comm] using hle

theorem summable_term {b : ℝ} (hb : 1 < b) : Summable (term b) := by
  have hb0 : 0 < b := by linarith
  have h := (summable_pole hb).mul_left (b/(b-1))
  refine Summable.of_nonneg_of_le (fun n => by unfold term; positivity) ?_ h
  intro n
  have hp := power_lower hb n
  have hbound : b^(n+1) * pole b n ≤ b/(b-1) := by
    rw [pole, ← div_eq_mul_inv]
    apply (div_le_div_iff₀ (den_pos hb n) (sub_pos.mpr hb)).mpr
    rw [pow_succ]
    nlinarith
  unfold term
  have hz : 0 ≤ pole b n := inv_nonneg.mpr (den_pos hb n).le
  calc
    _ = (b^(n+1)*pole b n)*pole b n := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hbound hz

/-- The diagonal product is a shifted Lambert term with its exact scale. -/
theorem diagonal_kernel {b : ℝ} (hb : 1 < b) (i n : ℕ) :
    kernel b i i n = (b^i)⁻¹ * term b (n+i) := by
  unfold kernel term
  have hbi : b^i ≠ 0 := pow_ne_zero _ (by linarith)
  rw [show n+i+1 = (n+1)+i by omega, pow_add]
  field_simp [hbi]
  ring

/-- Off-diagonal cancellation is an exact divided difference of simple
poles, valid in either order of the two shifts. -/
theorem off_diagonal_kernel {b : ℝ} (hb : 1 < b) {i j : ℕ}
    (hij : i ≠ j) (n : ℕ) :
    kernel b i j n = (b^j-b^i)⁻¹ * (pole b (n+i)-pole b (n+j)) := by
  have hdiff : b^j-b^i ≠ 0 := sub_ne_zero.mpr
    (fun h => hij ((pow_right_injective₀ (by linarith : 0 < b) (by linarith : b ≠ 1)) h.symm))
  have hi : b^(n+i+1)-1 ≠ 0 := ne_of_gt (den_pos hb (n+i))
  have hj : b^(n+j+1)-1 ≠ 0 := ne_of_gt (den_pos hb (n+j))
  have hpowi : b^(n+i+1) = b^(n+1)*b^i := by rw [← pow_add]; congr 1; omega
  have hpowj : b^(n+j+1) = b^(n+1)*b^j := by rw [← pow_add]; congr 1; omega
  unfold kernel pole
  rw [hpowi,hpowj]
  rw [hpowi] at hi
  rw [hpowj] at hj
  generalize hX : b^(n+1) = X at *
  generalize hU : b^i = U at *
  generalize hW : b^j = W at *
  field_simp [hdiff,hi,hj]
  ring

private theorem tail_hasSum {f : ℕ → ℝ} (h : Summable f) (i : ℕ) :
    HasSum (fun n => f (n+i)) ((∑' n, f n) - ∑ n ∈ range i, f n) := by
  have hs := (summable_nat_add_iff i).2 h
  have hv : (∑' n, f (n+i)) = (∑' n, f n) - ∑ n ∈ range i, f n := by
    linarith [h.sum_add_tsum_nat_add i]
  rw [← hv]
  exact hs.hasSum

/-- Exact mixed kernel including both finite boundary corrections.
All convergence is proved, rather than assumed. -/
theorem kernel_hasSum {b : ℝ} (hb : 1 < b) (i j : ℕ) :
    HasSum (kernel b i j) (diagonal b i j * lambert b + correction b i j) := by
  by_cases h : i=j
  · subst j
    have hh := (tail_hasSum (summable_term hb) i).mul_left (b^i)⁻¹
    rw [show kernel b i i = (fun n => (b^i)⁻¹ * term b (n+i)) from
      funext (diagonal_kernel hb i)]
    convert hh using 1
    simp [lambert, diagonal, correction]
    ring
  · have hh := ((tail_hasSum (summable_pole hb) i).sub
      (tail_hasSum (summable_pole hb) j)).mul_left (b^j-b^i)⁻¹
    rw [show kernel b i j = (fun n => (b^j-b^i)⁻¹ *
      (pole b (n+i)-pole b (n+j))) from funext (off_diagonal_kernel hb h)]
    convert hh using 1
    simp [diagonal, correction, h]

private theorem cast_pole (b : ℚ) (n : ℕ) :
    ((pole b n : ℚ) : ℝ) = pole (b:ℝ) n := by simp [pole]
private theorem cast_term (b : ℚ) (n : ℕ) :
    ((term b n : ℚ) : ℝ) = term (b:ℝ) n := by simp [term, cast_pole]
private theorem cast_diagonal (b : ℚ) (i j : ℕ) :
    ((diagonal b i j : ℚ) : ℝ) = diagonal (b:ℝ) i j := by
  by_cases h : i=j <;> simp [diagonal,h]
private theorem cast_correction (b : ℚ) (i j : ℕ) :
    ((correction b i j : ℚ) : ℝ) = correction (b:ℝ) i j := by
  by_cases h : i=j
  · simp [correction,h,cast_term]
  · simp [correction,h,cast_pole]

private theorem hasSum_finset {I : Type*} (s : Finset I)
    (f : I → ℕ → ℝ) (v : I → ℝ) (h : ∀ i ∈ s, HasSum (f i) (v i)) :
    HasSum (fun n => ∑ i ∈ s, f i n) (∑ i ∈ s, v i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    simpa [sum_insert hi] using
      ((h i (mem_insert_self i s)).add (ih fun j hj => h j (mem_insert_of_mem hj)))

/-- Signed filter product; both supports are finite and may include zeros. -/
noncomputable def filtered {m : ℕ} (b : ℚ) (A B : Fin m → ℚ) (n : ℕ) : ℝ :=
  ∑ i, ∑ j, ((A i*B j : ℚ):ℝ)*kernel (b:ℝ) i.val j.val n

/-- The actual product of the two signed simple-pole filters. -/
theorem filtered_eq_product {m : ℕ} (b : ℚ) (A B : Fin m → ℚ) (n : ℕ) :
    filtered b A B n = (b:ℝ)^(n+1) *
      (∑ i, (A i:ℝ)*pole (b:ℝ) (n+i.val)) *
      (∑ j, (B j:ℝ)*pole (b:ℝ) (n+j.val)) := by
  unfold filtered
  simp only [Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  simp [kernel]
  ring

/-- Coefficient of the sole irrational Lambert value. -/
def pairing {m : ℕ} (b : ℚ) (A B : Fin m → ℚ) : ℚ :=
  ∑ i, ∑ j, A i * B j * diagonal b i.val j.val

/-- The rational contribution of all boundary terms. -/
def boundary {m : ℕ} (b : ℚ) (A B : Fin m → ℚ) : ℚ :=
  ∑ i, ∑ j, A i * B j * correction b i.val j.val

/-- Mixed signed filters have an actual convergent sum, consisting of
one copy of the Lambert value and an explicitly rational correction. -/
theorem filtered_hasSum {m : ℕ} {b : ℚ} (hb : 1 < b)
    (A B : Fin m → ℚ) :
    HasSum (filtered b A B)
      ((pairing b A B:ℝ)*lambert (b:ℝ) + (boundary b A B:ℝ)) := by
  have hbR : (1:ℝ) < (b:ℝ) := by exact_mod_cast hb
  have h : ∀ i j : Fin m,
      HasSum (fun n => ((A i*B j : ℚ):ℝ)*kernel (b:ℝ) i.val j.val n)
        (((A i*B j*diagonal b i.val j.val:ℚ):ℝ)*lambert (b:ℝ) +
          ((A i*B j*correction b i.val j.val:ℚ):ℝ)) := by
    intro i j
    have hh := (kernel_hasSum hbR i.val j.val).mul_left ((A i*B j:ℚ):ℝ)
    convert hh using 1
    simp only [Rat.cast_mul, cast_diagonal, cast_correction]
    ring
  have hh := hasSum_finset (univ : Finset (Fin m))
    (fun i n => ∑ j, ((A i*B j:ℚ):ℝ)*kernel (b:ℝ) i.val j.val n)
    (fun i => ∑ j, (((A i*B j*diagonal b i.val j.val:ℚ):ℝ)*lambert (b:ℝ) +
      ((A i*B j*correction b i.val j.val:ℚ):ℝ)))
    (fun i _ => hasSum_finset univ _ _ (fun j _ => h i j))
  have hv : (∑ i, ∑ j, (((A i*B j*diagonal b i.val j.val:ℚ):ℝ)*lambert (b:ℝ) +
      ((A i*B j*correction b i.val j.val:ℚ):ℝ))) =
      (pairing b A B:ℝ)*lambert (b:ℝ) + (boundary b A B:ℝ) := by
    simp only [pairing, boundary, Rat.cast_sum, Finset.sum_add_distrib, ← Finset.sum_mul]
  rw [hv] at hh
  exact hh

/-- The scale is exactly the weighted diagonal inner product. -/
theorem pairing_eq_diagonal {m : ℕ} (b : ℚ) (A B : Fin m → ℚ) :
    pairing b A B = ∑ i, A i*B i*(b^i.val)⁻¹ := by
  unfold pairing
  apply sum_congr rfl
  intro i _
  simp [diagonal, Fin.val_eq_val, mul_ite]

/-- With the classical irrationality of the base value as a named premise,
a filtered sum is irrational exactly when its weighted diagonal is nonzero. -/
theorem irrational_filtered_iff {m : ℕ} {b : ℚ} (hb : 1 < b)
    (hZ : Irrational (lambert (b:ℝ))) (A B : Fin m → ℚ) :
    Irrational (∑' n, filtered b A B n) ↔ pairing b A B ≠ 0 := by
  rw [(filtered_hasSum hb A B).tsum_eq, irrational_add_ratCast_iff,
    irrational_ratCast_mul_iff]
  simp [hZ]

/-- Every nonzero signed filter has strictly positive weighted square norm,
so under the same base irrationality premise its self-product cannot cancel. -/
theorem self_pairing_pos {m : ℕ} {b : ℚ} (hb : 1 < b)
    {A : Fin m → ℚ} {i : Fin m} (hi : A i ≠ 0) : 0 < pairing b A A := by
  rw [pairing_eq_diagonal]
  have hb0 : 0 < b := by linarith
  have hp : 0 < A i*A i*(b^i.val)⁻¹ := by
    have hh : 0 < A i * A i := mul_self_pos.mpr hi
    positivity
  refine hp.trans_le (single_le_sum (f := fun j : Fin m => A j*A j*(b^j.val)⁻¹)
    (fun j _ => ?_) (mem_univ i))
  exact mul_nonneg (mul_self_nonneg _) (by positivity)

theorem irrational_self {m : ℕ} {b : ℚ} (hb : 1 < b)
    (hZ : Irrational (lambert (b:ℝ))) {A : Fin m → ℚ} {i : Fin m}
    (hi : A i ≠ 0) : Irrational (∑' n, filtered b A A n) :=
  (irrational_filtered_iff hb hZ A A).mpr (ne_of_gt (self_pairing_pos hb hi))

/-- Two nonzero mixed filters can cancel the Lambert coefficient exactly,
leaving the rational value 3. This equality does not need irrationality. -/
theorem mixed_cancellation_control :
    (∑' n, filtered 2 (fun i : Fin 2 => if i=0 then 1 else 2)
      (fun i : Fin 2 => if i=0 then 1 else -1) n) = 3 := by
  rw [(filtered_hasSum (by norm_num : (1:ℚ)<2) _ _).tsum_eq]
  norm_num [pairing, boundary, diagonal, correction, pole, term, Fin.sum_univ_two]

end LambertPair

#print axioms LambertPair.summable_pole
#print axioms LambertPair.summable_term
#print axioms LambertPair.diagonal_kernel
#print axioms LambertPair.off_diagonal_kernel
#print axioms LambertPair.kernel_hasSum
#print axioms LambertPair.filtered_eq_product
#print axioms LambertPair.filtered_hasSum
#print axioms LambertPair.pairing_eq_diagonal
#print axioms LambertPair.irrational_filtered_iff
#print axioms LambertPair.self_pairing_pos
#print axioms LambertPair.irrational_self
#print axioms LambertPair.mixed_cancellation_control
