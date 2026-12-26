/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Sharp shared-ball affine readout certificates

All affine readout scores observe one common perturbation in a real inner
product space. The loss of a chosen label against a competitor is governed
by the norm of the difference of their weights, not the sum of their separate
norms. The sharp uniform regret bound is attained; strict winner preservation
requires strict pairwise margins.

Motivation: Svyable/frontier-lab's margin-certificate and original-certificate
experiments, which certify independent score-coordinate intervals. This is an
independent exact statement about a common affine readout, not a proof about
the experiments' nonlinear normalization, floating-point arithmetic, or
transformer state evolution.
-/

@[expose] public section

open scoped InnerProductSpace

namespace SharedBallReadout

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- A maximizing perturbation for one linear functional over a ball. -/
noncomputable def extremal (d : E) (R : ℝ) : E := by
  classical
  exact if d = 0 then 0 else (R / ‖d‖) • d

theorem extremal_mem (d : E) {R : ℝ} (hR : 0 ≤ R) : ‖extremal d R‖ ≤ R := by
  classical
  by_cases hd : d = 0
  · simp [extremal, hd, hR]
  · have hnorm : 0 < ‖d‖ := norm_pos_iff.mpr hd
    rw [extremal, ite_eq_right hd, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (div_nonneg hR hnorm.le), div_mul_cancel₀ _ hnorm.ne']
theorem extremal_inner (d : E) (R : ℝ) :
    ⟪d, extremal d R⟫_ℝ = R * ‖d‖ := by
  classical
  by_cases hd : d = 0
  · simp [extremal, hd]
  · have hnorm : 0 < ‖d‖ := norm_pos_iff.mpr hd
    rw [extremal, ite_eq_right hd, real_inner_smul_right, real_inner_self_eq_norm_mul_norm]
    calc
      R / ‖d‖ * (‖d‖ * ‖d‖) = (R / ‖d‖ * ‖d‖) * ‖d‖ := by ring
      _ = R * ‖d‖ := by rw [div_mul_cancel₀ _ hnorm.ne']

theorem inner_bound (d e : E) {R : ℝ} (he : ‖e‖ ≤ R) :
    ⟪d,e⟫_ℝ ≤ R * ‖d‖ := by
  calc
    ⟪d,e⟫_ℝ ≤ ‖d‖ * ‖e‖ := real_inner_le_norm d e
    _ ≤ ‖d‖ * R := mul_le_mul_of_nonneg_left he (norm_nonneg _)
    _ = R * ‖d‖ := mul_comm _ _

theorem exact_support (d : E) {R : ℝ} (hR : 0 ≤ R) :
    (∀ e : E, ‖e‖ ≤ R → ⟪d,e⟫_ℝ ≤ R * ‖d‖) ∧
      ∃ e : E, ‖e‖ ≤ R ∧ ⟪d,e⟫_ℝ = R * ‖d‖ :=
  ⟨fun e he => inner_bound d e he, ⟨extremal d R, extremal_mem d hR, extremal_inner d R⟩⟩

variable {ι : Type*}

def score (b : ι → ℝ) (w : ι → E) (e : E) (i : ι) : ℝ := b i + ⟪w i,e⟫_ℝ

def gap (b : ι → ℝ) (w : ι → E) (e : E) (a i : ι) : ℝ :=
  score b w e i - score b w e a

noncomputable def pairBound (b : ι → ℝ) (w : ι → E) (R : ℝ) (a i : ι) : ℝ :=
  b i - b a + R * ‖w i - w a‖

theorem gap_eq (b : ι → ℝ) (w : ι → E) (e : E) (a i : ι) :
    gap b w e a i = b i - b a + ⟪w i - w a,e⟫_ℝ := by
  rw [gap, score, score, inner_sub_left]
  ring

theorem gap_le (b : ι → ℝ) (w : ι → E) {R : ℝ} (e : E) (he : ‖e‖ ≤ R) (a i : ι) :
    gap b w e a i ≤ pairBound b w R a i := by
  rw [gap_eq, pairBound]
  linarith only [inner_bound (w i - w a) e he]

/-- The pairwise bound is attained by an actual common-state perturbation. -/
theorem gap_attained (b : ι → ℝ) (w : ι → E) {R : ℝ} (hR : 0 ≤ R) (a i : ι) :
    ∃ e : E, ‖e‖ ≤ R ∧ gap b w e a i = pairBound b w R a i := by
  refine ⟨extremal (w i - w a) R, extremal_mem _ hR, ?_⟩
  rw [gap_eq, extremal_inner, pairBound]

/-- Exact uniform tolerance certificate, without finiteness of the label type. -/
theorem tolerance_iff (b : ι → ℝ) (w : ι → E) {R : ℝ} (hR : 0 ≤ R) (a : ι) (ε : ℝ) :
    (∀ e : E, ‖e‖ ≤ R → ∀ i, gap b w e a i ≤ ε) ↔
      ∀ i, pairBound b w R a i ≤ ε := by
  constructor
  · intro h i
    obtain ⟨e, he, hg⟩ := gap_attained b w hR a i
    rw [← hg]
    exact h e he i
  · intro h e he i
    exact (gap_le b w e he a i).trans (h i)

theorem unique_winner_iff (b : ι → ℝ) (w : ι → E) {R : ℝ} (hR : 0 ≤ R) (a : ι) :
    (∀ e : E, ‖e‖ ≤ R → ∀ i, i ≠ a → score b w e i < score b w e a) ↔
      ∀ i, i ≠ a → pairBound b w R a i < 0 := by
  constructor
  · intro h i hi
    obtain ⟨e, he, hg⟩ := gap_attained b w hR a i
    rw [← hg, gap, sub_neg]
    exact h e he i hi
  · intro h e he i hi
    have hh := (gap_le b w e he a i).trans_lt (h i hi)
    exact sub_neg.mp hh

/-- A zero pairwise margin admits a tie, including at the boundary of the ball. -/
theorem tie_attained (b : ι → ℝ) (w : ι → E) {R : ℝ} (hR : 0 ≤ R) (a i : ι)
    (h : pairBound b w R a i = 0) :
    ∃ e : E, ‖e‖ ≤ R ∧ score b w e i = score b w e a := by
  obtain ⟨e, he, hg⟩ := gap_attained b w hR a i
  exact ⟨e, he, sub_eq_zero.mp (hg.trans h)⟩

/-- A positive pairwise margin admits a strictly reversing perturbation. -/
theorem reversal_attained (b : ι → ℝ) (w : ι → E) {R : ℝ} (hR : 0 ≤ R) (a i : ι)
    (h : 0 < pairBound b w R a i) :
    ∃ e : E, ‖e‖ ≤ R ∧ score b w e a < score b w e i := by
  obtain ⟨e, he, hg⟩ := gap_attained b w hR a i
  rw [← hg, gap, sub_pos] at h
  exact ⟨e, he, h⟩

noncomputable def boxBound (b : ι → ℝ) (w : ι → E) (R : ℝ) (a i : ι) : ℝ :=
  b i - b a + R * (‖w i‖ + ‖w a‖)

omit [InnerProductSpace ℝ E] in
/-- The independent score-box tariff is never tighter than the exact common-ball
tariff when its coordinate radii are the individual row-norm bounds. -/
theorem pair_le_box (b : ι → ℝ) (w : ι → E) {R : ℝ} (hR : 0 ≤ R) (a i : ι) :
    pairBound b w R a i ≤ boxBound b w R a i := by
  rw [pairBound, boxBound]
  linarith only [mul_le_mul_of_nonneg_left (norm_sub_le (w i) (w a)) hR]

omit [InnerProductSpace ℝ E] in
theorem common_shift (b : ι → ℝ) (w : ι → E) (R c : ℝ) (u : E) (a i : ι) :
    pairBound (fun j => b j + c) (fun j => w j + u) R a i = pairBound b w R a i := by
  simp [pairBound, add_sub_add_right_eq_sub]

omit [InnerProductSpace ℝ E] in
theorem equal_weights (b : ι → ℝ) (w : ι → E) (R : ℝ) (a i : ι) (h : w i = w a) :
    pairBound b w R a i = b i - b a := by simp [pairBound, h]

omit [InnerProductSpace ℝ E] in
theorem zero_radius (b : ι → ℝ) (w : ι → E) (a i : ι) :
    pairBound b w 0 a i = b i - b a := by simp [pairBound]

section Finite

variable [Fintype ι]

/-- Regret includes the chosen label itself, and is therefore nonnegative. -/
noncomputable def regret (b : ι → ℝ) (w : ι → E) (e : E) (a : ι) : ℝ :=
  Finset.univ.sup' ⟨a, Finset.mem_univ _⟩ (fun i => gap b w e a i)

noncomputable def worst (b : ι → ℝ) (w : ι → E) (R : ℝ) (a : ι) : ℝ :=
  Finset.univ.sup' ⟨a, Finset.mem_univ _⟩ (fun i => pairBound b w R a i)

theorem regret_le_worst (b : ι → ℝ) (w : ι → E) {R : ℝ} (e : E) (he : ‖e‖ ≤ R) (a : ι) :
    regret b w e a ≤ worst b w R a := by
  unfold regret
  apply Finset.sup'_le
  intro i hi
  exact (gap_le b w e he a i).trans (Finset.le_sup' (fun j => pairBound b w R a j) hi)

theorem regret_nonneg (b : ι → ℝ) (w : ι → E) (e : E) (a : ι) :
    0 ≤ regret b w e a := by
  have h := Finset.le_sup' (fun i => gap b w e a i) (Finset.mem_univ a)
  simpa [regret, gap] using h

/-- Exact worst-case regret, with a maximizing common perturbation. The finite
maximum chooses a competitor; its one extremal direction attains the bound. -/
theorem worst_attained (b : ι → ℝ) (w : ι → E) {R : ℝ} (hR : 0 ≤ R) (a : ι) :
    ∃ e : E, ‖e‖ ≤ R ∧ regret b w e a = worst b w R a := by
  obtain ⟨i, hi, hm⟩ := Finset.exists_mem_eq_sup'
    (show (Finset.univ : Finset ι).Nonempty from ⟨a, Finset.mem_univ a⟩)
    (fun j => pairBound b w R a j)
  obtain ⟨e, he, hg⟩ := gap_attained b w hR a i
  refine ⟨e, he, le_antisymm (regret_le_worst b w e he a) ?_⟩
  change worst b w R a = pairBound b w R a i at hm
  rw [hm, ← hg]
  exact Finset.le_sup' (fun j => gap b w e a j) hi

theorem worst_regret_exact (b : ι → ℝ) (w : ι → E) {R : ℝ} (hR : 0 ≤ R) (a : ι) :
    (∀ e : E, ‖e‖ ≤ R → regret b w e a ≤ worst b w R a) ∧
      ∃ e : E, ‖e‖ ≤ R ∧ regret b w e a = worst b w R a :=
  ⟨fun e he => regret_le_worst b w e he a, worst_attained b w hR a⟩

end Finite

/-- Large identical readout weights give no pairwise uncertainty. The independent
box tariff would be 199, while the true upper regret against this competitor is -1. -/
theorem cancellation_control :
    pairBound (fun i : Bool => if i then 0 else 1) (fun _ => (100 : ℝ)) 1 false true = -1 ∧
    boxBound (fun i : Bool => if i then 0 else 1) (fun _ => (100 : ℝ)) 1 false true = 199 := by
  norm_num [pairBound, boxBound, Real.norm_eq_abs]

/-- Opposite one-dimensional directions realize equality with the box tariff. -/
theorem opposite_control :
    pairBound (fun _ : Bool => 0) (fun i => if i then (1 : ℝ) else -1) 1 false true = 2 ∧
    boxBound (fun _ : Bool => 0) (fun i => if i then (1 : ℝ) else -1) 1 false true = 2 := by
  norm_num [pairBound, boxBound, Real.norm_eq_abs]

end SharedBallReadout

#print axioms SharedBallReadout.exact_support
#print axioms SharedBallReadout.gap_attained
#print axioms SharedBallReadout.tolerance_iff
#print axioms SharedBallReadout.unique_winner_iff
#print axioms SharedBallReadout.tie_attained
#print axioms SharedBallReadout.reversal_attained
#print axioms SharedBallReadout.pair_le_box
#print axioms SharedBallReadout.common_shift
#print axioms SharedBallReadout.equal_weights
#print axioms SharedBallReadout.zero_radius
#print axioms SharedBallReadout.regret_nonneg
#print axioms SharedBallReadout.worst_regret_exact
#print axioms SharedBallReadout.cancellation_control
#print axioms SharedBallReadout.opposite_control
